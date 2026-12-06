import DoubleSpacetimeTheory.ElectronShell.Lithium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Lithium spectrum: correlated Hylleraas Li⁺ core, exact Slater integrals for neutral Li,
# core-penetration ordering, quantum defects, and alkali optical lines

This module extends `DoubleSpacetimeTheory.ElectronShell.Lithium` with:
1. Shared exact rational/real Hylleraas `Li⁺` (`1s² ¹S₀`) 1-, 3-, and 6-term core moments
   (`liHyll3*`, `liHyll6*`) reused by `LithiumResponse` and `LithiumExtended`.
2. Exact calculus radial orthogonality proofs for `2s_⊥` and `3p_⊥`.
3. Shared Slater radial integral primitives (`radOverlap`, `radMoment`, `radDipoleSq`,
   `radJ`, `radK`, `radFk`, `radGk`, `wilsonOrb2s`, `liDetEnergy`) and exact rational
   evaluation of neutral `Li I` (`1s² nl`) on the unified `a = 43/16` core.
4. Strict alkali term ordering, ionization energies, Ritz quantum defects, optical
   wavelengths, `2²P` Dirac spin–orbit scale, and neutral `⁷Li - ⁶Li` normal mass shift.
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Li⁺` (`1s² ¹S₀`) ground state (`Z = 3`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 3` (`-12 s u + s² - t²`). -/
def wPotLi : HyllPoly := [(-12, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def liHyllCoeffs3 : List ℚ := [1, 1 / 10, 1 / 50]
def liHyllCoeffs6 : List ℚ :=
  [1, 127 / 1000, 20 / 1000, -46 / 1000, 5 / 1000, -9 / 1000]

/-- Shared canonical Hylleraas `Li⁺` core values (certified by the exact rational theorems below
and reused across `LithiumResponse` and `LithiumExtended`). -/
abbrev liCoreExpQ : ℚ := 43 / 16
noncomputable abbrev liCoreEnergy : ℝ := -(1849 / 256 : ℝ)

noncomputable abbrev liHyll3S : ℝ := 31607 / 20000
noncomputable abbrev liHyll3T : ℝ := 5747 / 4000
noncomputable abbrev liHyll3V : ℝ := -32521 / 4000
noncomputable abbrev liHyll3k : ℝ := -liHyll3V / (2 * liHyll3T)
noncomputable abbrev liHyll3E : ℝ := -(liHyll3V ^ 2) / (4 * liHyll3T * liHyll3S)
noncomputable abbrev liHyll3r2 : ℝ := (45033 / 4000 : ℝ) / (liHyll3S * liHyll3k ^ 2)
noncomputable abbrev liHyll3u2 : ℝ := (94293 / 8000 : ℝ) / (liHyll3S * liHyll3k ^ 2)
noncomputable abbrev liHyll3s1 : ℝ := (40927 / 8000 : ℝ) / (liHyll3S * liHyll3k)
noncomputable abbrev liHyll3b1 : ℝ := (85839 / 8000 : ℝ) / (liHyll3S * 3 * liHyll3k ^ 2)
noncomputable abbrev liHyll3b2 : ℝ := (3867 / 64 : ℝ) / (liHyll3S * 6 * liHyll3k ^ 3)

noncomputable abbrev liHyll6S : ℝ := 1377609 / 1000000
noncomputable abbrev liHyll6T : ℝ := 2604869 / 2000000
noncomputable abbrev liHyll6V : ℝ := -28911783 / 4000000
noncomputable abbrev liHyll6MP : ℝ := 208933 / 4000000
noncomputable abbrev liHyll6k : ℝ := -liHyll6V / (2 * liHyll6T)
noncomputable abbrev liHyll6E : ℝ := -(liHyll6V ^ 2) / (4 * liHyll6T * liHyll6S)
noncomputable abbrev liHyll6mpAu : ℝ := liHyll6k ^ 2 * liHyll6MP / liHyll6S
noncomputable abbrev liHyll6r2 : ℝ := (302988003 / 32000000 : ℝ) / (liHyll6S * liHyll6k ^ 2)
noncomputable abbrev liHyll6u2 : ℝ := (78456999 / 8000000 : ℝ) / (liHyll6S * liHyll6k ^ 2)
noncomputable abbrev liHyll6s1 : ℝ := (70050357 / 16000000 : ℝ) / (liHyll6S * liHyll6k)
noncomputable abbrev liHyll6b1 : ℝ := (29214801 / 3200000 : ℝ) / (liHyll6S * 3 * liHyll6k ^ 2)
noncomputable abbrev liHyll6b2 : ℝ := (1618916403 / 32000000 : ℝ) / (liHyll6S * 6 * liHyll6k ^ 3)

/-- Exact 1-term screened monopole singlet of `Li⁺` (`Z = 3`):
`ζ_* = 43/16`, `E₁ = -1849/256 Ha`. -/
theorem lithium_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotLi) = -43 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (3 : ℚ) - 5 / 16 = 43 / 16 ∧
    -((3 : ℚ) - 5 / 16) ^ 2 = -1849 / 256 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values for `Li⁺` (`Z = 3`)
at `c = (1, 1/10, 1/50)`. -/
theorem lithium_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wVol) = 31607 / 20000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 hyllKinEntry = 5747 / 4000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wPotLi) = -32521 / 4000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 hyllMPEntry = 267 / 4000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wR2) = 45033 / 4000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wU2) = 94293 / 8000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wS1) = 40927 / 8000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wB1) = 85839 / 8000 ∧
    hyllQuadForm hyllBasis3 liHyllCoeffs3 (hyllWeightedEntry wB2) = 3867 / 64 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values for `Li⁺` (`Z = 3`)
at `c = (1, 127/1000, 20/1000, -46/1000, 5/1000, -9/1000)`. -/
theorem lithium_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wVol) = 1377609 / 1000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 hyllKinEntry = 2604869 / 2000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wPotLi) = -28911783 / 4000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 hyllMPEntry = 208933 / 4000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wR2) = 302988003 / 32000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wU2) = 78456999 / 8000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wS1) = 70050357 / 16000000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wB1) = 29214801 / 3200000 ∧
    hyllQuadForm hyllBasis6 liHyllCoeffs6 (hyllWeightedEntry wB2) = 1618916403 / 32000000 := by
  decide +kernel

/-- Virial-optimized Rayleigh–Ritz energies, correlation moments, mass-polarization shifts,
second ionization energies, `⁷Li⁺ - ⁶Li⁺` isotope shift, and rms core radius of `Li⁺`. -/
theorem lithium_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 6 / (43 / 16 : ℝ) ^ 2
    let r1r2_3 : ℝ := (liHyll3r2 - liHyll3u2) / 2
    let r1r2_6 : ℝ := (liHyll6r2 - liHyll6u2) / 2
    let E1_7 : ℝ := liCoreEnergy * liHa7
    let E3_7 : ℝ := liHyll3E * liHa7
    let dEmp7 : ℝ := liHyll6mpAu * (liMe / liM7) * liHaInf
    let dEmp6 : ℝ := liHyll6mpAu * (liMe / liM6) * liHaInf
    let E6_7 : ℝ := liHyll6E * liHa7 + dEmp7
    let E6_6 : ℝ := liHyll6E * liHa6 + dEmp6
    let I2_1 : ℝ := -E1_7 - (9 / 2 : ℝ) * liHa7
    let I2_3 : ℝ := -E3_7 - (9 / 2 : ℝ) * liHa7
    let I2_7 : ℝ := -E6_7 - (9 / 2 : ℝ) * liHa7
    let I2_6 : ℝ := -E6_6 - (9 / 2 : ℝ) * liHa6
    0.8307 < r2_1 ∧ r2_1 < 0.8308 ∧
      (-196.524 : ℝ) < E1_7 ∧ E1_7 < -196.522 ∧
      74.081 < I2_1 ∧ I2_1 < 74.082 ∧
      (-7.27803 : ℝ) < liHyll3E ∧ liHyll3E < -7.27802 ∧
      2.829 < liHyll3k ∧ liHyll3k < 2.830 ∧
      0.8898 < liHyll3r2 ∧ liHyll3r2 < 0.8900 ∧
      (-0.0209 : ℝ) < r1r2_3 ∧ r1r2_3 < -0.0208 ∧
      75.587 < I2_3 ∧ I2_3 < 75.589 ∧
      (-7.27928 : ℝ) < liHyll6E ∧ liHyll6E < -7.27927 ∧
      liHyll6E < liHyll3E ∧ liHyll3E < liCoreEnergy ∧
      2.774 < liHyll6k ∧ liHyll6k < 2.775 ∧
      0.8926 < liHyll6r2 ∧ liHyll6r2 < 0.8928 ∧
      (-0.0160 : ℝ) < r1r2_6 ∧ r1r2_6 < -0.0159 ∧
      0.2919 < liHyll6mpAu ∧ liHyll6mpAu < 0.2920 ∧
      0.000621 < dEmp7 ∧ dEmp7 < 0.000622 ∧
      0.000724 < dEmp6 ∧ dEmp6 < 0.000725 ∧
      (-198.064 : ℝ) < E6_7 ∧ E6_7 < -198.062 ∧
      75.621 < I2_7 ∧ I2_7 < 75.622 ∧
      0.001087 < I2_7 - I2_6 ∧ I2_7 - I2_6 < 0.001089 ∧
      35.35 ^ 2 < (liHyll6r2 / 2) * (liA0 * 1e12) ^ 2 ∧
      (liHyll6r2 / 2) * (liA0 * 1e12) ^ 2 < 35.36 ^ 2 := by
  dsimp only
  norm_num

/-! ### 2. Exact calculus radial orthogonality for `2s_⊥` and `3p_⊥` -/

/-- Exact two-exponent Wilson `2s_⊥` orthogonality:
`∫₀^∞ r² e^{-a r} (r e^{-b r} - c e^{-a r}) dr = 0 ↔ c = 24 a³ / (a + b)⁴`. -/
theorem lithium_2s_wilson_orthogonality {a b c : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-(a + b) * r)) -
        c * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(2 * a) * r)) = 0 ↔
      c = 24 * a ^ 3 / (a + b) ^ 4 := by
  have h2a : 0 < 2 * a := by positivity
  rw [laplace_pow_integral hab 3, laplace_pow_integral h2a 2]
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h3f, h2f]
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  have hab4 : (a + b) ^ 4 ≠ 0 := pow_ne_zero 4 hab.ne'
  constructor
  · intro h
    have hmul : 24 * a ^ 3 - c * (a + b) ^ 4 = 0 := by
      have h1 : (24 * a ^ 3 - c * (a + b) ^ 4) / (4 * a ^ 3 * (a + b) ^ 4) = 0 := by
        rw [← h]; field_simp [ha.ne', ha3, hab.ne', hab4]; ring
      exact (div_eq_zero_iff.mp h1).resolve_right (by positivity)
    exact eq_div_of_mul_eq hab4 (by linarith)
  · intro hc
    rw [hc]; field_simp [ha.ne', ha3, hab.ne', hab4]; ring

/-- Exact `3p_⊥` orthogonality against `2p`:
`∫₀^∞ r² (r e^{-b₂ r}) (r - c r²) e^{-b₃ r} dr = 0 ↔ c = (b₂ + b₃) / 5`. -/
theorem lithium_3p_orthogonality {b₂ b₃ c : ℝ} (hsum : 0 < b₂ + b₃) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * Real.exp (-(b₂ + b₃) * r)) -
        c * (∫ r in Set.Ioi (0 : ℝ), r ^ 5 * Real.exp (-(b₂ + b₃) * r)) = 0 ↔
      c = (b₂ + b₃) / 5 := by
  rw [laplace_pow_integral hsum 4, laplace_pow_integral hsum 5]
  have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have h5f : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h4f, h5f]
  have hs5 : (b₂ + b₃) ^ 5 ≠ 0 := pow_ne_zero 5 hsum.ne'
  have hs6 : (b₂ + b₃) ^ 6 ≠ 0 := pow_ne_zero 6 hsum.ne'
  constructor
  · intro h
    have hmul : 24 * (b₂ + b₃) - 120 * c = 0 := by
      have h1 : (24 * (b₂ + b₃) - 120 * c) / (b₂ + b₃) ^ 6 = 0 := by
        rw [← h]; field_simp [hsum.ne', hs5, hs6]; ring
      exact (div_eq_zero_iff.mp h1).resolve_right hs6
    linarith
  · intro hc
    rw [hc]; field_simp [hsum.ne', hs5, hs6]; ring

/-! ### 3. Shared Slater radial primitives & neutral `Li I` (`1s² nl`) on the unified `a = 43/16` core -/

def radOverlap (R1 R2 : RadPoly) : ℚ :=
  radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 2, a))

def radMoment (R : RadPoly) (p : ℕ) : ℚ :=
  radInt ((radMul R R).map fun (c, n, a) => (c, n + 2 + p, a)) / radNormSq R

def radDipoleSq (R1 R2 : RadPoly) : ℚ :=
  let d := radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 3, a))
  d ^ 2 / (radNormSq R1 * radNormSq R2)

/-- Normalized direct Coulomb Slater integral `J(R1, R2) = F⁰(R1, R2)`. -/
def radJ (R1 R2 : RadPoly) : ℚ :=
  slaterRk (radMul R1 R1) (radMul R2 R2) 0 / (radNormSq R1 * radNormSq R2)

/-- Normalized `s–nl` exchange integral `K_l(R1, R2) = G^l(R1, R2) / (2 l + 1)`. -/
def radK (R1 R2 : RadPoly) (l : ℕ) : ℚ :=
  slaterRk (radMul R1 R2) (radMul R1 R2) l / (((2 * l + 1 : ℕ) : ℚ) * radNormSq R1 * radNormSq R2)

/-- Normalized intra-shell Slater `F^k(R, R)` integral. -/
def radFk (R : RadPoly) (k : ℕ) : ℚ :=
  slaterRk (radMul R R) (radMul R R) k / (radNormSq R * radNormSq R)

/-- Normalized inter-shell Slater `G^k(R1, R2)` integral. -/
def radGk (R1 R2 : RadPoly) (k : ℕ) : ℚ :=
  slaterRk (radMul R1 R2) (radMul R1 R2) k / (radNormSq R1 * radNormSq R2)

/-- Two-exponent Wilson `2s_⊥` radial orbital `r e^{-b r} - (24 a³ / (a + b)⁴) e^{-a r}`
orthogonal to `1s(a)`. -/
def wilsonOrb2s (a b : ℚ) : RadPoly :=
  [(1, 1, b), (-(24 * a ^ 3 / (a + b) ^ 4), 0, a)]

/-- Exact three-electron single-determinant energy `E(1s² nl) = 2 h₁ + h₂ + J₁₁ + 2 J₁₂ - K₁₂`
at nuclear charge `Z = 3`. -/
def liDetEnergy (R1 R2 : RadPoly) (l : ℕ) : ℚ :=
  2 * radOneElec R1 0 3 + radOneElec R2 l 3 + radJ R1 R1 + 2 * radJ R1 R2 - radK R1 R2 l

-- Unified frozen-core radial orbitals (`a = 43/16`, exact screened `Li⁺` core exponent):
def liOrb1s : RadPoly := [(1, 0, liCoreExpQ)]
def liOrb2s : RadPoly := wilsonOrb2s liCoreExpQ (16 / 25)

def liOrb2s3p : RadPoly :=
  let b : ℚ := 33 / 50
  let d : ℚ := 9 / 4
  let c := radOverlap liOrb1s [(1, 1, b)] / radOverlap liOrb1s [(1, 0, d)]
  [(1, 1, b), (-c, 0, d)]

def liOrb2p : RadPoly := [(1, 1, 21 / 40)]

def liOrb3p : RadPoly :=
  let b2p : ℚ := 21 / 40
  let b3p : ℚ := 17 / 50
  [(1, 1, b3p), (-(b2p + b3p) / 5, 2, b3p)]

def liOrb3d : RadPoly := [(1, 2, 1 / 3)]

def liOrb3s : RadPoly :=
  let raw : RadPoly := [(1, 2, 9 / 25)]
  let s1 := radOverlap liOrb1s raw / radNormSq liOrb1s
  let s2 := radOverlap liOrb2s raw / radNormSq liOrb2s
  raw ++ liOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    liOrb2s.map (fun (c, n, a) => (-s2 * c, n, a))

/-- Exact rational verification of orthogonality, core/valence moments, dipole matrix element,
and single-determinant energies for neutral `Li I` (`2s`, 3-param `2s`, `2p`, `3p`, `3d`) on
the unified `1s(43/16)²` core. -/
theorem lithium_excited_slater_main :
    radOverlap liOrb1s liOrb2s = 0 ∧
    radOverlap liOrb1s liOrb2s3p = 0 ∧
    radOverlap liOrb2p liOrb3p = 0 ∧
    (-7.41792 : ℚ) < liDetEnergy liOrb1s liOrb2s 0 ∧
    liDetEnergy liOrb1s liOrb2s 0 < -7.41791 ∧
    (-7.41897 : ℚ) < liDetEnergy liOrb1s liOrb2s3p 0 ∧
    liDetEnergy liOrb1s liOrb2s3p 0 < -7.41896 ∧
    (-7.35040 : ℚ) < liDetEnergy liOrb1s liOrb2p 1 ∧
    liDetEnergy liOrb1s liOrb2p 1 < -7.35039 ∧
    (-7.27915 : ℚ) < liDetEnergy liOrb1s liOrb3p 1 ∧
    liDetEnergy liOrb1s liOrb3p 1 < -7.27914 ∧
    (-7.27822 : ℚ) < liDetEnergy liOrb1s liOrb3d 2 ∧
    liDetEnergy liOrb1s liOrb3d 2 < -7.27821 ∧
    radMoment liOrb1s 1 = 24 / 43 ∧
    (3.962 : ℚ) < radMoment liOrb2s 1 ∧ radMoment liOrb2s 1 < 3.963 ∧
    (18.723 : ℚ) < radMoment liOrb2s 2 ∧ radMoment liOrb2s 2 < 18.724 ∧
    (17.820 : ℚ) < radDipoleSq liOrb2s liOrb2p ∧
    radDipoleSq liOrb2s liOrb2p < 17.821 := by
  decide +kernel

/-- Exact rational verification of `3s_⊥` orthogonality against both `1s(43/16)` and `2s_⊥(16/25)`
and its single-determinant energy window `E(1s² 3s) ∈ (-7.29566, -7.29565) Ha`. -/
theorem lithium_excited_slater_3s :
    radOverlap liOrb1s liOrb3s = 0 ∧
    radOverlap liOrb2s liOrb3s = 0 ∧
    (-7.29566 : ℚ) < liDetEnergy liOrb1s liOrb3s 0 ∧
    liDetEnergy liOrb1s liOrb3s 0 < -7.29565 := by
  decide +kernel

/-! ### 4. Level ordering, quantum defects, optical wavelengths, fine structure, and isotope shift -/

/-- Strict alkali term ordering, first ionization energies, Ritz quantum defects, principal
optical wavelengths, `2²P` Dirac spin–orbit scale, and neutral `⁷Li - ⁶Li` normal mass shift. -/
theorem lithium_term_ordering_defects_and_wavelengths :
    let E_2s : ℝ := -7.417913
    let E_2s3 : ℝ := -7.418968
    let E_2p : ℝ := -7.350391
    let E_3s : ℝ := -7.295656
    let E_3p : ℝ := -7.279142
    let E_3d : ℝ := -7.278216
    let T_2s : ℝ := liCoreEnergy - E_2s
    let T_2p : ℝ := liCoreEnergy - E_2p
    let T_3s : ℝ := liCoreEnergy - E_3s
    let T_3p : ℝ := liCoreEnergy - E_3p
    let T_3d : ℝ := liCoreEnergy - E_3d
    let I1_2p : ℝ := T_2s * liHa7
    let I1_3p : ℝ := (liCoreEnergy - E_2s3) * liHa7
    let I1_exact7 : ℝ := 0.19814691 * liHa7
    let I1_exact6 : ℝ := 0.19814691 * liHa6
    let nms_MHz : ℝ := (I1_exact7 - I1_exact6) * liE / liH / 1e6
    let Ry7_cm : ℝ := liRy7 * liE / (liH * liC * 100)
    let fs2p_H_cm : ℝ := (1 / 16 : ℝ) * liAlpha ^ 2 * Ry7_cm
    let a0_pm : ℝ := (liH / (2 * π * liMe * liC * liAlpha)) * 1e12
    E_2s < E_2p ∧ E_2p < E_3s ∧ E_3s < E_3p ∧ E_3p < E_3d ∧ E_3d < liCoreEnergy ∧ liCoreEnergy < 0 ∧
      5.312 < I1_2p ∧ I1_2p < 5.314 ∧
      5.341 < I1_3p ∧ I1_3p < 5.342 ∧
      5.3914 < I1_exact7 ∧ I1_exact7 < 5.3915 ∧
      (14.0 : ℝ) < 75.6401 / 5.39172 ∧
      (1 / (2 - 0.399 : ℝ) ^ 2 < 2 * T_2s ∧ 2 * T_2s < 1 / (2 - 0.401 : ℝ) ^ 2) ∧
      (1 / (2 - 0.021 : ℝ) ^ 2 < 2 * T_2p ∧ 2 * T_2p < 1 / (2 - 0.022 : ℝ) ^ 2) ∧
      (1 / (3 - 0.382 : ℝ) ^ 2 < 2 * T_3s ∧ 2 * T_3s < 1 / (3 - 0.384 : ℝ) ^ 2) ∧
      (1 / (3 - 0.024 : ℝ) ^ 2 < 2 * T_3p ∧ 2 * T_3p < 1 / (3 - 0.026 : ℝ) ^ 2) ∧
      (1 / (3 : ℝ) ^ 2 < 2 * T_3d ∧ 2 * T_3d < 1 / (3 - 0.0002 : ℝ) ^ 2) ∧
      674.8 < liHcNm / ((E_2p - E_2s) * liHa7) ∧ liHcNm / ((E_2p - E_2s) * liHa7) < 674.9 ∧
      328.3 < liHcNm / ((E_3p - E_2s) * liHa7) ∧ liHcNm / ((E_3p - E_2s) * liHa7) < 328.4 ∧
      832.4 < liHcNm / ((E_3s - E_2p) * liHa7) ∧ liHcNm / ((E_3s - E_2p) * liHa7) < 832.6 ∧
      631.3 < liHcNm / ((E_3d - E_2p) * liHa7) ∧ liHcNm / ((E_3d - E_2p) * liHa7) < 631.4 ∧
      0.365 < fs2p_H_cm ∧ fs2p_H_cm < 0.366 ∧
      0.978 ^ 4 < 0.3350 / fs2p_H_cm ∧ 0.3350 / fs2p_H_cm < 0.980 ^ 4 ∧
      16967 < nms_MHz ∧ nms_MHz < 16969 ∧
      228.9 ^ 2 < 18.7235 * a0_pm ^ 2 ∧ 18.7235 * a0_pm ^ 2 < 229.1 ^ 2 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hden : 0 < 2 * π * liMe * liC * liAlpha := by positivity
  have ha0_lo : (52.917 : ℝ) < (liH / (2 * π * liMe * liC * liAlpha)) * 1e12 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    have h2 : (52.917 : ℝ) * (2 * 3.141593 * liMe * liC * liAlpha) < liH * 1e12 := by norm_num
    nlinarith
  have ha0_hi : (liH / (2 * π * liMe * liC * liAlpha)) * 1e12 < (52.918 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have h2 : liH * 1e12 < (52.918 : ℝ) * (2 * 3.141592 * liMe * liC * liAlpha) := by norm_num
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by nlinarith, by nlinarith⟩

end DoubleSpacetimeTheory
