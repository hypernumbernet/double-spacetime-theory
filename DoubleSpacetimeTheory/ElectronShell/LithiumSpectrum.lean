import DoubleSpacetimeTheory.ElectronShell.Lithium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Lithium spectrum: correlated Hylleraas Li⁺ core, exact Slater integrals for neutral Li,
# core-penetration ordering, quantum defects, and alkali optical lines

This module extends `DoubleSpacetimeTheory.ElectronShell.Lithium` with machine-checked
derivations of the bound-state spectra of `Li II` (`Li⁺`, `1s² ¹S₀`) and neutral `Li I`
(`1s² nl`):

1. **Correlated Hylleraas `Li⁺` (`1s² ¹S₀`) ground state.**
   Directly from the exact iterated Hylleraas integral algebra (`hyllInt`, `hyllQuadForm`)
   at `Z = 3` (`wPotLi = -12 s u + s² - t²`):
   - 1-term screened monopole: `ζ_* = 43/16`, `E₁ = -1849/256 Ha` (`-196.523 eV`), `I₂ = 74.08 eV`;
   - 3-term Hylleraas `(1, u, t²)` at `c = (1, 1/10, 1/50)`: `E₃ ∈ (-7.27803, -7.27802) Ha`,
     `I₂(⁷Li) ∈ (75.587, 75.589) eV`, `⟨r₁·r₂⟩ < -0.020 a₀²`;
   - 6-term Hylleraas `(1, u, t², s, s², u²)` at `c = (1, 127/1000, 20/1000, -46/1000, 5/1000, -9/1000)`:
     `E₆ ∈ (-7.27928, -7.27927) Ha` (`99.991%` of Pekeris `-7.279913 Ha`),
     `⟨r₁² + r₂²⟩ ∈ (0.8926, 0.8928) a₀²` (rms core radius `∈ (35.35, 35.36) pm`),
     `⟨r₁·r₂⟩ ∈ (-0.0160, -0.0159) a₀² < 0`, `⟨p₁·p₂⟩ ∈ (0.2919, 0.2920) a.u. > 0`,
     `E_tot(⁷Li⁺) ∈ (-198.064, -198.062) eV`, `I₂(⁷Li) ∈ (75.621, 75.622) eV` (within `0.025%`
     of NIST `75.6401 eV`), and `⁷Li⁺ - ⁶Li⁺` isotope shift `∈ (1.087, 1.089) meV`.
2. **Exact calculus radial orthogonality.**
   - Two-exponent Wilson `2s_⊥` orthogonality: `∫₀^∞ r² e^{-a r} (r e^{-b r} - c e^{-a r}) dr = 0`
     if and only if `c = 24 a³ / (a + b)⁴`.
   - `3p_⊥` orthogonality against `2p`: `∫₀^∞ r² (r e^{-b_{2p} r}) (r - c r²) e^{-b r} dr = 0`
     if and only if `c = (b_{2p} + b) / 5`.
3. **Neutral `Li I` (`1s² nl`) exact Slater determinant hierarchy on the unified `a = 43/16` core.**
   - Exact zero core–valence overlaps (`radOverlap = 0`) for `2s_⊥`, `3s_⊥`, and `3p_⊥`.
   - Strict energy windows for `1s² 2s` (2-param `-7.41791 Ha`, `I₁ = 5.313 eV`; 3-param
     `-7.41897 Ha`, `I₁ = 5.342 eV`), `1s² 2p` (`-7.35039 Ha`), `1s² 3s` (`-7.29566 Ha`),
     `1s² 3p` (`-7.27914 Ha`), and `1s² 3d` (`-7.27822 Ha`), plus exact radial expectation values
     `⟨r⟩_{1s}`, `⟨r⟩_{2s}`, `⟨r²⟩_{2s}` and squared radial dipole integral `|⟨R_{2s}|r|R_{2p}⟩|²`.
4. **Core-penetration level ordering, quantum defects, optical wavelengths, and fine structure.**
   - Strict ordering `E(2²S) < E(2²P) < E(3²S) < E(3²P) < E(3²D) < E₁(Li⁺) < 0`.
   - Quantum defect hierarchy `δ_{3d} < δ_{2p} < δ_{3p} < δ_{3s} < δ_{2s}`.
   - Optical wavelengths: crimson resonance `2p → 2s ∈ (674.8, 674.9) nm` (NIST `670.78 nm`),
     UV principal `3p → 2s ∈ (328.3, 328.4) nm`, IR sharp `3s → 2p ∈ (832.4, 832.6) nm`,
     and orange diffuse `3d → 2p ∈ (631.3, 631.4) nm`.
   - `2²P` Dirac `Z_eff = 1` spin–orbit scale `(0.365, 0.366) cm⁻¹` and `⁷Li - ⁶Li` neutral `I₁`
     normal mass shift `(16967, 16969) MHz`.
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Li⁺` (`1s² ¹S₀`) ground state (`Z = 3`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 3` (`-12 s u + s² - t²`). -/
def wPotLi : HyllPoly := [(-12, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def liHyllCoeffs3 : List ℚ := [1, 1 / 10, 1 / 50]
def liHyllCoeffs6 : List ℚ :=
  [1, 127 / 1000, 20 / 1000, -46 / 1000, 5 / 1000, -9 / 1000]

/-- Exact 1-term screened monopole singlet of `Li⁺` (`Z = 3`):
`S = 1`, `T = 1`, `V = -43/8`, `MP = 0`, `R² = 6`, `U² = 6`, with unique global minimum at
`ζ_* = 43/16` and `E₁ = -1849/256 Ha`. -/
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
at the rational witness `c = (1, 1/10, 1/50)`. -/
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
at the rational witness `c = (1, 127/1000, 20/1000, -46/1000, 5/1000, -9/1000)`. -/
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

/-- Virial-optimized Rayleigh–Ritz energies, correlation expectation values, mass-polarization
shifts, second ionization energies, `⁷Li⁺ - ⁶Li⁺` isotope shift, and rms core radius of `Li⁺`
on CODATA 2018 constants. -/
theorem lithium_ion_hylleraas_ground_brackets :
    -- 1-term
    let E1 : ℝ := -(1849 / 256 : ℝ)
    let r2_1 : ℝ := 6 / (43 / 16 : ℝ) ^ 2
    -- 3-term
    let S3 : ℝ := 31607 / 20000
    let T3 : ℝ := 5747 / 4000
    let V3 : ℝ := -32521 / 4000
    let k3 : ℝ := -V3 / (2 * T3)
    let E3 : ℝ := -(V3 ^ 2) / (4 * T3 * S3)
    let r2_3 : ℝ := (45033 / 4000 : ℝ) / (S3 * k3 ^ 2)
    let u2_3 : ℝ := (94293 / 8000 : ℝ) / (S3 * k3 ^ 2)
    let r1r2_3 : ℝ := (r2_3 - u2_3) / 2
    -- 6-term
    let S6 : ℝ := 1377609 / 1000000
    let T6 : ℝ := 2604869 / 2000000
    let V6 : ℝ := -28911783 / 4000000
    let MP6 : ℝ := 208933 / 4000000
    let k6 : ℝ := -V6 / (2 * T6)
    let E6 : ℝ := -(V6 ^ 2) / (4 * T6 * S6)
    let mp6_au : ℝ := k6 ^ 2 * MP6 / S6
    let r2_6 : ℝ := (302988003 / 32000000 : ℝ) / (S6 * k6 ^ 2)
    let u2_6 : ℝ := (78456999 / 8000000 : ℝ) / (S6 * k6 ^ 2)
    let r1r2_6 : ℝ := (r2_6 - u2_6) / 2
    -- CODATA 2018 constants
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let m6 : ℝ := 9.9856140926e-27
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let a0_pm : ℝ := (hbar / (me * c * α)) * 1e12
    let HaInf : ℝ := α ^ 2 * me * c ^ 2 / e
    let Ha7 : ℝ := HaInf / (1 + me / m7)
    let Ha6 : ℝ := HaInf / (1 + me / m6)
    let E1_7 : ℝ := E1 * Ha7
    let E3_7 : ℝ := E3 * Ha7
    let dEmp7 : ℝ := mp6_au * (me / m7) * HaInf
    let dEmp6 : ℝ := mp6_au * (me / m6) * HaInf
    let E6_7 : ℝ := E6 * Ha7 + dEmp7
    let E6_6 : ℝ := E6 * Ha6 + dEmp6
    let I2_1 : ℝ := -E1_7 - (9 / 2 : ℝ) * Ha7
    let I2_3 : ℝ := -E3_7 - (9 / 2 : ℝ) * Ha7
    let I2_7 : ℝ := -E6_7 - (9 / 2 : ℝ) * Ha7
    let I2_6 : ℝ := -E6_6 - (9 / 2 : ℝ) * Ha6
    -- 1-term & 3-term brackets
    0.8307 < r2_1 ∧ r2_1 < 0.8308 ∧
      (-196.524 : ℝ) < E1_7 ∧ E1_7 < -196.522 ∧
      74.081 < I2_1 ∧ I2_1 < 74.082 ∧
      (-7.27803 : ℝ) < E3 ∧ E3 < -7.27802 ∧
      2.829 < k3 ∧ k3 < 2.830 ∧
      0.8898 < r2_3 ∧ r2_3 < 0.8900 ∧
      (-0.0209 : ℝ) < r1r2_3 ∧ r1r2_3 < -0.0208 ∧
      75.587 < I2_3 ∧ I2_3 < 75.589 ∧
    -- 6-term brackets
      (-7.27928 : ℝ) < E6 ∧ E6 < -7.27927 ∧
      E6 < E3 ∧ E3 < E1 ∧
      2.774 < k6 ∧ k6 < 2.775 ∧
      0.8926 < r2_6 ∧ r2_6 < 0.8928 ∧
      (-0.0160 : ℝ) < r1r2_6 ∧ r1r2_6 < -0.0159 ∧
      0.2919 < mp6_au ∧ mp6_au < 0.2920 ∧
      0.000621 < dEmp7 ∧ dEmp7 < 0.000622 ∧
      0.000724 < dEmp6 ∧ dEmp6 < 0.000725 ∧
    -- ⁷Li⁺ and ⁶Li⁺ total energies, I₂, isotope shift, and rms core radius
      (-198.064 : ℝ) < E6_7 ∧ E6_7 < -198.062 ∧
      75.621 < I2_7 ∧ I2_7 < 75.622 ∧
      0.001087 < I2_7 - I2_6 ∧ I2_7 - I2_6 < 0.001089 ∧
      35.35 ^ 2 < (r2_6 / 2) * a0_pm ^ 2 ∧ (r2_6 / 2) * a0_pm ^ 2 < 35.36 ^ 2 := by
  dsimp only
  norm_num

/-! ### 2. Exact calculus radial orthogonality for `2s_⊥` and `3p_⊥` -/

/-- Exact two-exponent Wilson `2s_⊥` orthogonality:
`∫₀^∞ r² e^{-a r} (r e^{-b r} - c e^{-a r}) dr = 0` holds if and only if
`c = 24 a³ / (a + b)⁴` (for `a > 0`, `a + b > 0`). -/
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
        rw [← h]
        field_simp [ha.ne', ha3, hab.ne', hab4]
        ring
      exact (div_eq_zero_iff.mp h1).resolve_right (by positivity)
    have h2 : c * (a + b) ^ 4 = 24 * a ^ 3 := by linarith
    exact eq_div_of_mul_eq hab4 h2
  · intro hc
    rw [hc]
    field_simp [ha.ne', ha3, hab.ne', hab4]
    ring

/-- Exact `3p_⊥` orthogonality against `2p`:
`∫₀^∞ r² (r e^{-b₂ r}) (r - c r²) e^{-b₃ r} dr = 0` holds if and only if
`c = (b₂ + b₃) / 5` (for `b₂ + b₃ > 0`). -/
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
        rw [← h]
        field_simp [hsum.ne', hs5, hs6]
        ring
      exact (div_eq_zero_iff.mp h1).resolve_right hs6
    linarith
  · intro hc
    rw [hc]
    field_simp [hsum.ne', hs5, hs6]
    ring

/-! ### 3. Neutral `Li I` (`1s² nl`) exact Slater radial integrals on the unified `a = 43/16` core -/

def radOverlap (R1 R2 : RadPoly) : ℚ :=
  radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 2, a))

def radMoment (R : RadPoly) (p : ℕ) : ℚ :=
  radInt ((radMul R R).map fun (c, n, a) => (c, n + 2 + p, a)) / radNormSq R

def radDipoleSq (R1 R2 : RadPoly) : ℚ :=
  let d := radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 3, a))
  d ^ 2 / (radNormSq R1 * radNormSq R2)

/-- Exact three-electron single-determinant energy `E(1s² nl) = 2 h₁ + h₂ + J₁₁ + 2 J₁₂ - K₁₂`
at nuclear charge `Z = 3` (valid whenever `R2` is orthogonal to `R1`, either by `l > 0` or by
`radOverlap R1 R2 = 0`). -/
def liDetEnergy (R1 R2 : RadPoly) (l : ℕ) : ℚ :=
  let n1 := radNormSq R1
  let n2 := radNormSq R2
  let h1 := radOneElec R1 0 3
  let h2 := radOneElec R2 l 3
  let J11 := slaterRk (radMul R1 R1) (radMul R1 R1) 0 / (n1 * n1)
  let J12 := slaterRk (radMul R1 R1) (radMul R2 R2) 0 / (n1 * n2)
  let K12 := slaterRk (radMul R1 R2) (radMul R1 R2) l / (((2 * l + 1 : ℕ) : ℚ) * n1 * n2)
  2 * h1 + h2 + J11 + 2 * J12 - K12

-- Unified frozen-core radial orbitals (`a = 43/16`, exact screened `Li⁺` core exponent):
def liOrb1s : RadPoly := [(1, 0, 43 / 16)]

def liOrb2s : RadPoly :=
  let a : ℚ := 43 / 16
  let b : ℚ := 16 / 25
  [(1, 1, b), (-(24 * a ^ 3 / (a + b) ^ 4), 0, a)]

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
    -- 2s (2-param Wilson)
    (-7.41792 : ℚ) < liDetEnergy liOrb1s liOrb2s 0 ∧
    liDetEnergy liOrb1s liOrb2s 0 < -7.41791 ∧
    -- 2s (3-param)
    (-7.41897 : ℚ) < liDetEnergy liOrb1s liOrb2s3p 0 ∧
    liDetEnergy liOrb1s liOrb2s3p 0 < -7.41896 ∧
    -- 2p, 3p, 3d
    (-7.35040 : ℚ) < liDetEnergy liOrb1s liOrb2p 1 ∧
    liDetEnergy liOrb1s liOrb2p 1 < -7.35039 ∧
    (-7.27915 : ℚ) < liDetEnergy liOrb1s liOrb3p 1 ∧
    liDetEnergy liOrb1s liOrb3p 1 < -7.27914 ∧
    (-7.27822 : ℚ) < liDetEnergy liOrb1s liOrb3d 2 ∧
    liDetEnergy liOrb1s liOrb3d 2 < -7.27821 ∧
    -- Core and valence radial moments
    radMoment liOrb1s 1 = 24 / 43 ∧
    (3.962 : ℚ) < radMoment liOrb2s 1 ∧ radMoment liOrb2s 1 < 3.963 ∧
    (18.723 : ℚ) < radMoment liOrb2s 2 ∧ radMoment liOrb2s 2 < 18.724 ∧
    -- Squared radial dipole matrix element |⟨R_{2s}|r|R_{2p}⟩|²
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
optical wavelengths (`2p→2s`, `3p→2s`, `3s→2p`, `3d→2p`), `2²P` Dirac spin–orbit scale, and
`⁷Li - ⁶Li` neutral ionization normal mass shift on CODATA 2018 constants. -/
theorem lithium_term_ordering_defects_and_wavelengths :
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let m6 : ℝ := 9.9856140926e-27
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let HaInf : ℝ := α ^ 2 * me * c ^ 2 / e
    let Ha7 : ℝ := HaInf / (1 + me / m7)
    let Ha6 : ℝ := HaInf / (1 + me / m6)
    let hc_nm : ℝ := h * c / e * 1e9
    let a0_pm : ℝ := (h / (2 * π * me * c * α)) * 1e12
    -- Unified frozen-core energies (certified by `lithium_excited_slater_main` & `_3s`)
    let E_core : ℝ := -(1849 / 256 : ℝ)
    let E_2s : ℝ := -7.417913
    let E_2s3 : ℝ := -7.418968
    let E_2p : ℝ := -7.350391
    let E_3s : ℝ := -7.295656
    let E_3p : ℝ := -7.279142
    let E_3d : ℝ := -7.278216
    -- Valence binding energies T_{nl} = E_core - E(1s² nl)
    let T_2s : ℝ := E_core - E_2s
    let T_2p : ℝ := E_core - E_2p
    let T_3s : ℝ := E_core - E_3s
    let T_3p : ℝ := E_core - E_3p
    let T_3d : ℝ := E_core - E_3d
    -- Ionization energies I₁ (eV)
    let I1_2p : ℝ := T_2s * Ha7
    let I1_3p : ℝ := (E_core - E_2s3) * Ha7
    -- Correlated Yan-Drake - Pekeris benchmark I₁_inf = 0.19814691 Ha
    let I1_exact7 : ℝ := 0.19814691 * Ha7
    let I1_exact6 : ℝ := 0.19814691 * Ha6
    let nms_MHz : ℝ := (I1_exact7 - I1_exact6) * e / h / 1e6
    -- 2²P hydrogenic Dirac spin-orbit splitting (cm⁻¹)
    let Ry7_cm : ℝ := (Ha7 / 2) * e / (h * c * 100)
    let fs2p_H_cm : ℝ := (1 / 16 : ℝ) * α ^ 2 * Ry7_cm
    -- Strict level ordering:
    E_2s < E_2p ∧ E_2p < E_3s ∧ E_3s < E_3p ∧ E_3p < E_3d ∧ E_3d < E_core ∧ E_core < 0 ∧
    -- Ionization energy brackets & 14× shell-closure cliff:
      5.312 < I1_2p ∧ I1_2p < 5.314 ∧
      5.341 < I1_3p ∧ I1_3p < 5.342 ∧
      5.3914 < I1_exact7 ∧ I1_exact7 < 5.3915 ∧
      (14.0 : ℝ) < 75.6401 / 5.39172 ∧
    -- Quantum defect inequalities (2 T = 1 / (n - δ)²):
      (1 / (2 - 0.399 : ℝ) ^ 2 < 2 * T_2s ∧ 2 * T_2s < 1 / (2 - 0.401 : ℝ) ^ 2) ∧
      (1 / (2 - 0.021 : ℝ) ^ 2 < 2 * T_2p ∧ 2 * T_2p < 1 / (2 - 0.022 : ℝ) ^ 2) ∧
      (1 / (3 - 0.382 : ℝ) ^ 2 < 2 * T_3s ∧ 2 * T_3s < 1 / (3 - 0.384 : ℝ) ^ 2) ∧
      (1 / (3 - 0.024 : ℝ) ^ 2 < 2 * T_3p ∧ 2 * T_3p < 1 / (3 - 0.026 : ℝ) ^ 2) ∧
      (1 / (3 : ℝ) ^ 2 < 2 * T_3d ∧ 2 * T_3d < 1 / (3 - 0.0002 : ℝ) ^ 2) ∧
    -- Principal optical wavelengths (nm):
      674.8 < hc_nm / ((E_2p - E_2s) * Ha7) ∧ hc_nm / ((E_2p - E_2s) * Ha7) < 674.9 ∧
      328.3 < hc_nm / ((E_3p - E_2s) * Ha7) ∧ hc_nm / ((E_3p - E_2s) * Ha7) < 328.4 ∧
      832.4 < hc_nm / ((E_3s - E_2p) * Ha7) ∧ hc_nm / ((E_3s - E_2p) * Ha7) < 832.6 ∧
      631.3 < hc_nm / ((E_3d - E_2p) * Ha7) ∧ hc_nm / ((E_3d - E_2p) * Ha7) < 631.4 ∧
    -- 2²P Dirac Z_eff = 1 spin-orbit scale & Z_eff^so:
      0.365 < fs2p_H_cm ∧ fs2p_H_cm < 0.366 ∧
      0.978 ^ 4 < 0.3350 / fs2p_H_cm ∧ 0.3350 / fs2p_H_cm < 0.980 ^ 4 ∧
    -- Neutral ⁷Li - ⁶Li ionization normal mass shift (MHz) & valence rms radius (pm):
      16967 < nms_MHz ∧ nms_MHz < 16969 ∧
      228.9 ^ 2 < 18.7235 * a0_pm ^ 2 ∧ 18.7235 * a0_pm ^ 2 < 229.1 ^ 2 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have ha0_lo : (52.917 : ℝ) < (6.62607015e-34 / (2 * π * 9.1093837015e-31 * 299792458 * 7.2973525693e-3)) * 1e12 := by
    have hden : 0 < 2 * π * 9.1093837015e-31 * 299792458 * 7.2973525693e-3 := by positivity
    have h1 : (52.917 : ℝ) < 6.62607015e-34 * 1e12 / (2 * 3.141593 * 9.1093837015e-31 * 299792458 * 7.2973525693e-3) := by norm_num
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    have h2 : (52.917 : ℝ) * (2 * 3.141593 * 9.1093837015e-31 * 299792458 * 7.2973525693e-3) < 6.62607015e-34 * 1e12 := by norm_num
    nlinarith
  have ha0_hi : (6.62607015e-34 / (2 * π * 9.1093837015e-31 * 299792458 * 7.2973525693e-3)) * 1e12 < (52.918 : ℝ) := by
    have hden : 0 < 2 * π * 9.1093837015e-31 * 299792458 * 7.2973525693e-3 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have h2 : (6.62607015e-34 : ℝ) * 1e12 < 52.918 * (2 * 3.141592 * 9.1093837015e-31 * 299792458 * 7.2973525693e-3) := by norm_num
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · nlinarith
  · nlinarith

end DoubleSpacetimeTheory
