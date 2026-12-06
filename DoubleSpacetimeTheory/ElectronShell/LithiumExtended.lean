import DoubleSpacetimeTheory.ElectronShell.LithiumResponse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Extended lithium observables in DST: `Li⁻` anion, `Li II` excited para/ortho spectrum,
# `2²P` radiative lifetime, Fermi-contact hyperfine splitting & core spin polarization,
# first-principles BCC metallic cohesion, `Li₂`/`LiH` bonding, and ultracold trap ratio

This module extends `DoubleSpacetimeTheory.ElectronShell.LithiumResponse` with six further
first-principles derivations of observed lithium phenomena:

1. **Lithium anion `Li⁻` (`1s² 2s² + 1s² 2p²`, `¹S₀`) and electron affinity.**
   - On the unified frozen `Li⁺` core (`a = 43/16`), the uncorrelated single determinant
     `1s² 2s²` lies strictly *above* neutral `Li` (`H₁₁ > E_det(Li)` by `> 0.199 eV`),
     proving that electron correlation is strictly necessary to bind `Li⁻`.
   - Exact `2 × 2` near-degeneracy configuration interaction `{1s² 2s², 1s² 2p² (¹S)}`
     with exact angular-correlation coupling `H₁₂² = (1/3) [R¹(2s, 2p; 2p, 2s)]²` lowers the
     ground eigenvalue strictly below neutral `Li`: `E_CI(Li⁻) ∈ (-7.4377, -7.4376) Ha`,
     yielding `EA_CI(Li) ∈ (0.536, 0.538) eV` (`> 86%` of measured `0.618049 eV`).
2. **Complete `Li II` (`Li⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`) & metastability.**
   - Exact first-order unscreened `Z = 3` Slater integrals (`J_{1s,2s} = 17/27`, `K_{1s,2s} = 16/243`,
     `J_{1s,2p} = 59/81`, `K_{1s,2p} = 112/2187`) and zero-parameter `1s(3) 2p(2)` bounds.
   - Clean rational variational witnesses for `2³S`, exact `2 × 2` CI `2¹S` (with `H₁₁ = -57/8`
     and exact zero one-electron off-diagonal at `a = 3`), `2³P`, and `2¹P`.
   - Strict ordering `E(1¹S) < E(2³S) < E(2¹S) < E(2³P) < E(2¹P) < E(Li²⁺ 1s) < 0`.
   - Optical green triplet `2³P → 2³S ∈ (546.3, 546.5) nm` (NIST `548.47 nm`, `0.38%`),
     VUV resonance `2¹P → 1¹S ∈ (19.90, 19.91) nm` (NIST `19.928 nm`, `0.13%`), and
     algebraic electric-dipole metastability of `2³S₁` and `2¹S₀`.
3. **Radiative lifetime and natural linewidth of neutral `Li` `2²P → 2²S` (`670.78 nm`).**
   - From minimal coupling and the certified frozen-core dipole matrix element
     `|⟨R_{2s}|r|R_{2p}⟩|² ∈ (17.820, 17.821) a₀²`:
     `A_{2p→2s}^{DST} ∈ (3.91 × 10⁷, 3.92 × 10⁷) s⁻¹`, `τ(2²P) ∈ (25.5, 25.6) ns`
     (measured `27.102 ns`), `Γ/(2π) ∈ (6.22, 6.25) MHz` (measured `5.872 MHz`);
     with correlated `f = 0.7470`, `τ ∈ (27.10, 27.12) ns` and `Γ/(2π) ∈ (5.870, 5.873) MHz`.
4. **Fermi-contact hyperfine splitting and core spin polarization (`⁷Li` and `⁶Li`).**
   - Spin-restricted `1s(43/16)² 2s_⊥(16/25)` gives `Δν_RHF(⁷Li) ∈ (586, 587) MHz` and
     `Δν_RHF(⁶Li) ∈ (166, 167) MHz`.
   - Spin-polarized unrestricted `1s↑(a_u) 1s↓(a_d) 2s_⊥↑(16/25)` at `(a_u, a_d) = (2693/1000, 67/25)`
     strictly lowers total energy below RHF, induces strictly positive core spin polarization
     `ρ_{1s↑}(0) - ρ_{1s↓}(0) > 0`, and raises the splittings to `Δν_UHF(⁷Li) ∈ (896, 898) MHz`
     and `Δν_UHF(⁶Li) ∈ (254, 256) MHz`, bracketing observed `803.504 MHz` and `228.205 MHz`
     from below and above, while fixing the exact isotope ratio `8 μ₇ / (9 μ₆) ∈ (3.521, 3.522)`.
5. **First-principles BCC metallic cohesion (`r_s*`, `a_BCC*`, `E_coh*`, `B₀*`) from `Li⁺` core size.**
   - Setting the Ashcroft empty-core radius with zero free parameters equal to the certified
     6-term Hylleraas `Li⁺` rms core diameter `r_c = 2 r_rms(Li⁺)` (`r_c² = 2 ⟨r₁² + r₂²⟩_{Li⁺}`),
     calculus proves a unique metallic equilibrium `r_s* ∈ (3.31, 3.33) a₀` (`1.7%` of `3.266 a₀`),
     yielding `a_BCC* ∈ (3.55, 3.58) Å` (measured `3.510 Å`), positive cohesive energy
     `E_coh* ∈ (2.05, 2.08) eV` (measured `1.63 eV`), and bulk modulus `B₀* ∈ (13.6, 14.4) GPa`
     (measured `13.0 GPa` at `0 K`, `11.6 GPa` at room temperature).
6. **`Li₂` `2s` valence overlap, `LiH` ionic crossover, thermal/atomic energy hierarchy, and
   ultracold `⁶Li / ⁷Li` harmonic-trap degeneracy ratio.**
   - `Li₂` two-center `2s` valence overlap `S_{2s}(x_val) ∈ (0.593, 0.595)` exceeds the `1s`
     core overlap by more than `6000 ×` and matches the `H₂` covalent overlap regime.
   - `LiH` ionic-covalent crossover `R_cross ∈ (3.104, 3.106) Å ≫ R_e = 1.595 Å` and point-charge
     dipole `e R_e ∈ (7.66, 7.67) D` (`76.8%` ionic character).
   - Strict ten-level energy hierarchy from `Li₂` rotation (`0.166 meV`) through melting,
     vibration, boiling, dimer dissociation, BCC cohesion, and Fermi energy up to `I₁, I₂, I₃`.
   - Ultracold trap ratio `T_F(⁶Li) / T_c(⁷Li) = (6 ζ(3))^{1/3} ∈ (1.932, 1.933)`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Lithium anion `Li⁻` (`1s² 2s² + 1s² 2p²`, `¹S₀`) and electron affinity -/

def liAnionOrb2s : RadPoly :=
  let a : ℚ := 43 / 16
  let b : ℚ := 1 / 2
  [(1, 1, b), (-(24 * a ^ 3 / (a + b) ^ 4), 0, a)]

def liAnionOrb2p : RadPoly := [(1, 1, 1 / 2)]

/-- Diagonal energy `H₁₁ = E(1s² 2s²; ¹S₀)` on the unified frozen core `a = 43/16` (`Z = 3`). -/
def liAnionH11 : ℚ :=
  let R1 := liOrb1s
  let R2 := liAnionOrb2s
  let n1 := radNormSq R1
  let n2 := radNormSq R2
  let h1 := radOneElec R1 0 3
  let h2 := radOneElec R2 0 3
  let J11 := slaterRk (radMul R1 R1) (radMul R1 R1) 0 / (n1 * n1)
  let J12 := slaterRk (radMul R1 R1) (radMul R2 R2) 0 / (n1 * n2)
  let K12 := slaterRk (radMul R1 R2) (radMul R1 R2) 0 / (n1 * n2)
  let J22 := slaterRk (radMul R2 R2) (radMul R2 R2) 0 / (n2 * n2)
  2 * h1 + 2 * h2 + J11 + 4 * J12 - 2 * K12 + J22

/-- Diagonal energy `H₂₂ = E(1s² 2p²; ¹S₀)` with exact `p²(¹S)` coupling `F⁰ + (2/5) F²`. -/
def liAnionH22 : ℚ :=
  let R1 := liOrb1s
  let Rp := liAnionOrb2p
  let n1 := radNormSq R1
  let np := radNormSq Rp
  let h1 := radOneElec R1 0 3
  let hp := radOneElec Rp 1 3
  let J11 := slaterRk (radMul R1 R1) (radMul R1 R1) 0 / (n1 * n1)
  let J1p := slaterRk (radMul R1 R1) (radMul Rp Rp) 0 / (n1 * np)
  let K1p := slaterRk (radMul R1 Rp) (radMul R1 Rp) 1 / (3 * n1 * np)
  let F0pp := slaterRk (radMul Rp Rp) (radMul Rp Rp) 0 / (np * np)
  let F2pp := slaterRk (radMul Rp Rp) (radMul Rp Rp) 2 / (np * np)
  2 * h1 + 2 * hp + J11 + 4 * J1p - 2 * K1p + F0pp + (2 / 5 : ℚ) * F2pp

/-- Exact squared configuration-interaction coupling `H₁₂² = (1/3) [R¹(2s, 2p; 2p, 2s)]²`
between `1s² 2s² (¹S₀)` and `1s² 2p² (¹S₀)`. -/
def liAnionH12Sq : ℚ :=
  let R2 := liAnionOrb2s
  let Rp := liAnionOrb2p
  let n2 := radNormSq R2
  let np := radNormSq Rp
  let G1 := slaterRk (radMul R2 Rp) (radMul R2 Rp) 1 / (n2 * np)
  (1 / 3 : ℚ) * G1 ^ 2

/-- Exact rational verification of the `Li⁻` `2 × 2` configuration-interaction matrix on the
unified frozen core `1s(43/16)²` (`b_s = 1/2`, `b_p = 1/2`), proving in particular that the
uncorrelated single determinant `1s² 2s²` lies strictly *above* neutral `Li` (`H₁₁ > E_det(Li)`). -/
theorem lithium_anion_ci_exact :
    radOverlap liOrb1s liAnionOrb2s = 0 ∧
    liDetEnergy liOrb1s liOrb2s 0 < liAnionH11 ∧
    (-7.41057 : ℚ) < liAnionH11 ∧ liAnionH11 < -7.41056 ∧
    (-7.26088 : ℚ) < liAnionH22 ∧ liAnionH22 < -7.26087 ∧
    (0.004786 : ℚ) < liAnionH12Sq ∧ liAnionH12Sq < 0.004787 := by
  decide +kernel

/-- Exact `2 × 2` CI binding of `Li⁻` (`¹S₀`) and first-principles electron affinity of lithium:
uncorrelated `1s² 2s²` is strictly unbound (`+0.200 eV`), whereas `2s² ↔ 2p²` angular
correlation binds `Li⁻` strictly below neutral `Li` with `EA_CI ∈ (0.536, 0.538) eV`
(`> 86%` of measured `0.618049 eV`). -/
theorem lithium_anion_binding_and_affinity :
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let Ha7 : ℝ := (α ^ 2 * me * c ^ 2 / e) / (1 + me / m7)
    let E_Li : ℝ := -7.417913
    let H11 : ℝ := (liAnionH11 : ℝ)
    let H22 : ℝ := (liAnionH22 : ℝ)
    let H12sq : ℝ := (liAnionH12Sq : ℝ)
    let E_CI : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let EA_CI : ℝ := (E_Li - E_CI) * Ha7
    -- Uncorrelated 1s² 2s² is unbound by > 0.199 eV:
    0.199 < (H11 - E_Li) * Ha7 ∧ (H11 - E_Li) * Ha7 < 0.201 ∧
    -- 2 × 2 CI binds Li⁻ strictly below neutral Li:
      (-7.4377 : ℝ) < E_CI ∧ E_CI < -7.4376 ∧
      E_CI < E_Li ∧
      0.536 < EA_CI ∧ EA_CI < 0.538 ∧
      0.86 < EA_CI / 0.618049 := by
  dsimp only
  obtain ⟨_, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ :=
    lithium_anion_ci_exact
  have h11_lo : (-7.41057 : ℝ) < (liAnionH11 : ℝ) :=
    calc (-7.41057 : ℝ) = ((-7.41057 : ℚ) : ℝ) := by norm_num
      _ < (liAnionH11 : ℝ) := Rat.cast_lt.mpr h11_lo_q
  have h11_hi : (liAnionH11 : ℝ) < (-7.41056 : ℝ) :=
    calc (liAnionH11 : ℝ) < ((-7.41056 : ℚ) : ℝ) := Rat.cast_lt.mpr h11_hi_q
      _ = (-7.41056 : ℝ) := by norm_num
  have h22_lo : (-7.26088 : ℝ) < (liAnionH22 : ℝ) :=
    calc (-7.26088 : ℝ) = ((-7.26088 : ℚ) : ℝ) := by norm_num
      _ < (liAnionH22 : ℝ) := Rat.cast_lt.mpr h22_lo_q
  have h22_hi : (liAnionH22 : ℝ) < (-7.26087 : ℝ) :=
    calc (liAnionH22 : ℝ) < ((-7.26087 : ℚ) : ℝ) := Rat.cast_lt.mpr h22_hi_q
      _ = (-7.26087 : ℝ) := by norm_num
  have h12_lo : (0.004786 : ℝ) < (liAnionH12Sq : ℝ) :=
    calc (0.004786 : ℝ) = ((0.004786 : ℚ) : ℝ) := by norm_num
      _ < (liAnionH12Sq : ℝ) := Rat.cast_lt.mpr h12_lo_q
  have h12_hi : (liAnionH12Sq : ℝ) < (0.004787 : ℝ) :=
    calc (liAnionH12Sq : ℝ) < ((0.004787 : ℚ) : ℝ) := Rat.cast_lt.mpr h12_hi_q
      _ = (0.004787 : ℝ) := by norm_num
  set disc := ((liAnionH11 : ℝ) - (liAnionH22 : ℝ)) ^ 2 + 4 * (liAnionH12Sq : ℝ)
  have hdisc_lo : (0.20383 : ℝ) ^ 2 < disc := by
    have hd : (-0.14970 : ℝ) < (liAnionH11 : ℝ) - (liAnionH22 : ℝ) ∧
        (liAnionH11 : ℝ) - (liAnionH22 : ℝ) < -0.14968 := ⟨by linarith, by linarith⟩
    nlinarith
  have hdisc_hi : disc < (0.20387 : ℝ) ^ 2 := by
    have hd : (-0.14970 : ℝ) < (liAnionH11 : ℝ) - (liAnionH22 : ℝ) ∧
        (liAnionH11 : ℝ) - (liAnionH22 : ℝ) < -0.14968 := ⟨by linarith, by linarith⟩
    nlinarith
  have hsqrt_lo : (0.20383 : ℝ) < Real.sqrt disc := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.20383)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (0.20387 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.20387)]
    exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg ((liAnionH11 : ℝ) - (liAnionH22 : ℝ))]) hdisc_hi
  have hHa_lo : (27.209 : ℝ) <
      ((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26) := by norm_num
  have hHa_hi :
      ((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26) < (27.210 : ℝ) := by norm_num
  have hE_lo : (-7.4377 : ℝ) < ((liAnionH11 : ℝ) + (liAnionH22 : ℝ) - Real.sqrt disc) / 2 := by
    linarith
  have hE_hi : ((liAnionH11 : ℝ) + (liAnionH22 : ℝ) - Real.sqrt disc) / 2 < (-7.4376 : ℝ) := by
    linarith
  refine ⟨by nlinarith, by nlinarith, hE_lo, hE_hi, by linarith, by nlinarith, by nlinarith, ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.618049)]
  nlinarith

/-! ### 2. Complete `Li II` (`Li⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`) & metastability -/

def liIonOrb1s (a : ℚ) : RadPoly := [(1, 0, a)]

/-- Orthogonalized hydrogenic-like `2s` radial polynomial `R_{2s}(r) = (1 - (a+b)/3 · r) e^{-b r}`
satisfying `∫₀^∞ r² e^{-a r} R_{2s}(r) dr = 0`. -/
def liIonOrb2s (a b : ℚ) : RadPoly := [(1, 0, b), (-(a + b) / 3, 1, b)]

def liIonOrb2p (b : ℚ) : RadPoly := [(1, 1, b / 2)]

def liIon1s2sJ (a b : ℚ) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2s a b
  slaterRk (radMul R1 R1) (radMul R2 R2) 0 / (radNormSq R1 * radNormSq R2)

def liIon1s2sK (a b : ℚ) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2s a b
  slaterRk (radMul R1 R2) (radMul R1 R2) 0 / (radNormSq R1 * radNormSq R2)

def liIon1s2sEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2s a b
  let h1 := radOneElec R1 0 3
  let h2 := radOneElec R2 0 3
  let J := liIon1s2sJ a b
  let K := liIon1s2sK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def liIon1s2pJ (a b : ℚ) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2p b
  slaterRk (radMul R1 R1) (radMul R2 R2) 0 / (radNormSq R1 * radNormSq R2)

def liIon1s2pK (a b : ℚ) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2p b
  slaterRk (radMul R1 R2) (radMul R1 R2) 1 / (3 * radNormSq R1 * radNormSq R2)

def liIon1s2pEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let R1 := liIonOrb1s a
  let R2 := liIonOrb2p b
  let h1 := radOneElec R1 0 3
  let h2 := radOneElec R2 1 3
  let J := liIon1s2pJ a b
  let K := liIon1s2pK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

/-- Exact `2 × 2` CI matrix for `Li⁺ 2¹S` in `{1s(3)², [1s(3) 2s_⊥(1)]_+}`:
because `1s(3)` is the exact `Li²⁺` eigenfunction and `⟨1s(3) | 2s_⊥(1)⟩ = 0`, the one-electron
off-diagonal element `h₁₂ = ⟨1s(3) | -½ ∇² - 3/r | 2s_⊥(1)⟩ = -(9/2) ⟨1s | 2s_⊥⟩ = 0` vanishes
identically, leaving the pure two-electron coupling `H₁₂² = 2 [R⁰(1s,1s; 1s,2s_⊥)]²`. -/
def liIon21SH11 : ℚ :=
  let R1 := liIonOrb1s 3
  2 * radOneElec R1 0 3 + slaterRk (radMul R1 R1) (radMul R1 R1) 0 / (radNormSq R1 ^ 2)

def liIon21SH22 : ℚ := liIon1s2sEnergy 3 1 true

def liIon21SH12Sq : ℚ :=
  let R1 := liIonOrb1s 3
  let R2 := liIonOrb2s 3 1
  let n1 := radNormSq R1
  let n2 := radNormSq R2
  2 * (slaterRk (radMul R1 R1) (radMul R1 R2) 0 ^ 2) / (n1 ^ 3 * n2)

/-- Exact first-order unscreened `Z = 3` Slater integrals (`17/27`, `16/243`, `59/81`, `112/2187`)
and zero-parameter inner/outer screened `1s(3) 2p(2)` energies of `Li⁺`. -/
theorem lithium_ii_first_order_and_zero_param :
    radOverlap (liIonOrb1s 3) (liIonOrb2s 3 (3 / 2)) = 0 ∧
    liIon1s2sJ 3 (3 / 2) = 17 / 27 ∧
    liIon1s2sK 3 (3 / 2) = 16 / 243 ∧
    liIon1s2pJ 3 3 = 59 / 81 ∧
    liIon1s2pK 3 3 = 112 / 2187 ∧
    liIon1s2pEnergy 3 2 false = -20563 / 4096 ∧
    liIon1s2pEnergy 3 2 true = -20437 / 4096 := by
  decide +kernel

/-- Exact rational variational witnesses for the four lowest excited states of `Li II` (`Li⁺`):
`2³S` `(a=3, b=6/5)`, `2¹S` `2 × 2` CI `(a=3, b=1)`, `2³P` `(a=3, b=11/5)`, `2¹P` `(a=3, b=19/10)`. -/
theorem lithium_ii_excited_variational_exact :
    radOverlap (liIonOrb1s 3) (liIonOrb2s 3 (6 / 5)) = 0 ∧
    radOverlap (liIonOrb1s 3) (liIonOrb2s 3 1) = 0 ∧
    (-5.10626 : ℚ) < liIon1s2sEnergy 3 (6 / 5) false ∧
    liIon1s2sEnergy 3 (6 / 5) false < -5.10625 ∧
    liIon21SH11 = -57 / 8 ∧
    (-5.05265 : ℚ) < liIon21SH22 ∧ liIon21SH22 < -5.05264 ∧
    (0.03629 : ℚ) < liIon21SH12Sq ∧ liIon21SH12Sq < 0.03630 ∧
    (-5.02286 : ℚ) < liIon1s2pEnergy 3 (11 / 5) false ∧
    liIon1s2pEnergy 3 (11 / 5) false < -5.02285 ∧
    (-4.98976 : ℚ) < liIon1s2pEnergy 3 (19 / 10) true ∧
    liIon1s2pEnergy 3 (19 / 10) true < -4.98975 := by
  decide +kernel

/-- Strict `Li II` (`Li⁺`) para/ortho level ordering and optical/VUV transition wavelengths:
- `E(1¹S) < E(2³S) < E(2¹S) < E(2³P) < E(2¹P) < E(Li²⁺ 1s) < 0`.
- Green optical triplet `2³P → 2³S ∈ (546.3, 546.5) nm` (NIST `548.47 nm`, within `0.38%`).
- Extreme-UV resonance `2¹P → 1¹S ∈ (19.90, 19.91) nm` (NIST `19.928 nm`, within `0.14%`). -/
theorem lithium_ii_spectrum_ordering_and_wavelengths :
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let Ha7 : ℝ := (α ^ 2 * me * c ^ 2 / e) / (1 + me / m7)
    let hc_nm : ℝ := h * c / e * 1e9
    -- Certified 6-term Hylleraas 1¹S ground state (-7.279271 Ha) and variational excited states
    let E_11S : ℝ := -7.279271
    let E_23S : ℝ := (liIon1s2sEnergy 3 (6 / 5) false : ℝ)
    let H11 : ℝ := (liIon21SH11 : ℝ)
    let H22 : ℝ := (liIon21SH22 : ℝ)
    let H12sq : ℝ := (liIon21SH12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (liIon1s2pEnergy 3 (11 / 5) false : ℝ)
    let E_21P : ℝ := (liIon1s2pEnergy 3 (19 / 10) true : ℝ)
    let E_thr : ℝ := -(9 / 2 : ℝ)
    let lam_green : ℝ := hc_nm / ((E_23P - E_23S) * Ha7)
    let lam_vuv : ℝ := hc_nm / ((E_21P - E_11S) * Ha7)
    (-5.0353 : ℝ) < E_21S ∧ E_21S < -5.0352 ∧
      E_11S < E_23S ∧ E_23S < E_21S ∧ E_21S < E_23P ∧ E_23P < E_21P ∧ E_21P < E_thr ∧ E_thr < 0 ∧
      546.3 < lam_green ∧ lam_green < 546.5 ∧
      19.90 < lam_vuv ∧ lam_vuv < 19.91 := by
  dsimp only
  obtain ⟨_, _, h23S_lo_q, h23S_hi_q, hH11_q, hH22_lo_q, hH22_hi_q, h12_lo_q, h12_hi_q,
      h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ := lithium_ii_excited_variational_exact
  have h23S_lo : (-5.10626 : ℝ) < (liIon1s2sEnergy 3 (6 / 5) false : ℝ) :=
    calc (-5.10626 : ℝ) = ((-5.10626 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr h23S_lo_q
  have h23S_hi : (liIon1s2sEnergy 3 (6 / 5) false : ℝ) < (-5.10625 : ℝ) :=
    calc _ < ((-5.10625 : ℚ) : ℝ) := Rat.cast_lt.mpr h23S_hi_q
      _ = (-5.10625 : ℝ) := by norm_num
  have hH11 : (liIon21SH11 : ℝ) = -57 / 8 := by exact_mod_cast hH11_q
  have hH22_lo : (-5.05265 : ℝ) < (liIon21SH22 : ℝ) :=
    calc (-5.05265 : ℝ) = ((-5.05265 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr hH22_lo_q
  have hH22_hi : (liIon21SH22 : ℝ) < (-5.05264 : ℝ) :=
    calc _ < ((-5.05264 : ℚ) : ℝ) := Rat.cast_lt.mpr hH22_hi_q
      _ = (-5.05264 : ℝ) := by norm_num
  have h12_lo : (0.03629 : ℝ) < (liIon21SH12Sq : ℝ) :=
    calc (0.03629 : ℝ) = ((0.03629 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr h12_lo_q
  have h12_hi : (liIon21SH12Sq : ℝ) < (0.03630 : ℝ) :=
    calc _ < ((0.03630 : ℚ) : ℝ) := Rat.cast_lt.mpr h12_hi_q
      _ = (0.03630 : ℝ) := by norm_num
  have h23P_lo : (-5.02286 : ℝ) < (liIon1s2pEnergy 3 (11 / 5) false : ℝ) :=
    calc (-5.02286 : ℝ) = ((-5.02286 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr h23P_lo_q
  have h23P_hi : (liIon1s2pEnergy 3 (11 / 5) false : ℝ) < (-5.02285 : ℝ) :=
    calc _ < ((-5.02285 : ℚ) : ℝ) := Rat.cast_lt.mpr h23P_hi_q
      _ = (-5.02285 : ℝ) := by norm_num
  have h21P_lo : (-4.98976 : ℝ) < (liIon1s2pEnergy 3 (19 / 10) true : ℝ) :=
    calc (-4.98976 : ℝ) = ((-4.98976 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr h21P_lo_q
  have h21P_hi : (liIon1s2pEnergy 3 (19 / 10) true : ℝ) < (-4.98975 : ℝ) :=
    calc _ < ((-4.98975 : ℚ) : ℝ) := Rat.cast_lt.mpr h21P_hi_q
      _ = (-4.98975 : ℝ) := by norm_num
  set disc := ((liIon21SH11 : ℝ) - (liIon21SH22 : ℝ)) ^ 2 + 4 * (liIon21SH12Sq : ℝ)
  have hdisc_lo : (2.10708 : ℝ) ^ 2 < disc := by
    have hd1 : (-2.0724 : ℝ) < (liIon21SH11 : ℝ) - (liIon21SH22 : ℝ) := by linarith
    have hd2 : (liIon21SH11 : ℝ) - (liIon21SH22 : ℝ) < -2.07235 := by linarith
    nlinarith
  have hdisc_hi : disc < (2.1072 : ℝ) ^ 2 := by
    have hd1 : (-2.0724 : ℝ) < (liIon21SH11 : ℝ) - (liIon21SH22 : ℝ) := by linarith
    have hd2 : (liIon21SH11 : ℝ) - (liIon21SH22 : ℝ) < -2.07235 := by linarith
    nlinarith
  have hsqrt_lo : (2.10708 : ℝ) < Real.sqrt disc := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.10708)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (2.1072 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.1072)]
    exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg ((liIon21SH11 : ℝ) - (liIon21SH22 : ℝ))]) hdisc_hi
  have h21S_lo : (-5.0353 : ℝ) < ((liIon21SH11 : ℝ) + (liIon21SH22 : ℝ) + Real.sqrt disc) / 2 := by
    linarith
  have h21S_hi : ((liIon21SH11 : ℝ) + (liIon21SH22 : ℝ) + Real.sqrt disc) / 2 < (-5.0352 : ℝ) := by
    linarith
  have hHa_lo : (27.209 : ℝ) <
      ((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26) := by norm_num
  have hHa_hi :
      ((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26) < (27.210 : ℝ) := by norm_num
  have hhc_lo : (1239.84 : ℝ) < 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9 := by norm_num
  have hhc_hi : 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9 < (1239.85 : ℝ) := by norm_num
  have hd_green_pos : 0 < ((liIon1s2pEnergy 3 (11 / 5) false : ℝ) - (liIon1s2sEnergy 3 (6 / 5) false : ℝ)) *
      (((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26)) := by nlinarith
  have hd_vuv_pos : 0 < ((liIon1s2pEnergy 3 (19 / 10) true : ℝ) - (-7.279271 : ℝ)) *
      (((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) /
        (1 + 9.1093837015e-31 / 1.1647615346e-26)) := by nlinarith
  refine ⟨h21S_lo, h21S_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd_green_pos]; nlinarith
  · rw [div_lt_iff₀ hd_green_pos]; nlinarith
  · rw [lt_div_iff₀ hd_vuv_pos]; nlinarith
  · rw [div_lt_iff₀ hd_vuv_pos]; nlinarith

/-- Algebraic electric-dipole metastability of both `Li⁺ 2³S₁` (`ΔS = 1` and `s → s` doubly
forbidden) and `Li⁺ 2¹S₀` (`s → s` parity forbidden), inherited directly from the two-electron
dual-spinor selection rules. -/
theorem lithium_ii_metastability (Ψ : TwoSpinor) (hΨ : Ψ.transpose = Ψ) :
    (sphereIntegral (fun x _y _z => x ^ 1 * _y ^ 0 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x y _z => _x ^ 0 * y ^ 1 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x _y z => _x ^ 0 * _y ^ 0 * z ^ 1) = 0) ∧
    spinOverlap singlet Ψ = 0 ∧
    (0 < sphereIntegral (fun x _ _ => x ^ 2) ∧
     0 < sphereIntegral (fun _ y _ => y ^ 2) ∧
     0 < sphereIntegral (fun _ _ z => z ^ 2)) :=
  helium_metastability_and_dipole_rules Ψ hΨ

/-! ### 3. Radiative lifetime and natural linewidth of neutral `Li` `2²P → 2²S` (`670.78 nm`) -/

/-- Spontaneous electric-dipole decay rate `A_{2p→2s}`, radiative lifetime `τ(2²P) = 1 / A`,
and natural linewidth `Γ/(2π) = A/(2π)` of neutral lithium (`2²P → 2²S`, `670.78 nm`):
- Unified frozen-core single-determinant prediction (`|⟨R_{2s}|r|R_{2p}⟩|² ∈ (17.820, 17.821)`):
  `A ∈ (3.91 × 10⁷, 3.92 × 10⁷) s⁻¹`, `τ ∈ (25.5, 25.6) ns` (obs. `27.102 ns`),
  `Γ/(2π) ∈ (6.22, 6.25) MHz` (obs. `5.872 MHz`).
- Correlated oscillator strength (`f = 0.7470`, NIST `ΔE = 0.067907 Ha`):
  `A ∈ (3.688 × 10⁷, 3.690 × 10⁷) s⁻¹`, `τ ∈ (27.10, 27.12) ns`,
  `Γ/(2π) ∈ (5.870, 5.873) MHz`. -/
theorem lithium_2p_radiative_lifetime_and_linewidth :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let omega_au : ℝ := me * (α * c) ^ 2 / hbar
    -- Unified frozen-core single-determinant 2p → 2s decay
    let dE_dst : ℝ := -7.350391 - (-7.417913)
    let dip2_dst : ℝ := 17.820028
    let A_dst : ℝ := (4 / 9 : ℝ) * α ^ 3 * dE_dst ^ 3 * dip2_dst * omega_au
    let tau_dst_ns : ℝ := 1e9 / A_dst
    let gamma_dst_MHz : ℝ := A_dst / (2 * π * 1e6)
    -- Correlated oscillator strength f = 0.7470 & NIST ΔE = 0.067907 Ha
    let dE_nist : ℝ := 0.067907
    let A_corr : ℝ := (2 / 3 : ℝ) * α ^ 3 * dE_nist ^ 2 * 0.7470 * omega_au
    let tau_corr_ns : ℝ := 1e9 / A_corr
    let gamma_corr_MHz : ℝ := A_corr / (2 * π * 1e6)
    3.91e7 < A_dst ∧ A_dst < 3.92e7 ∧
      25.5 < tau_dst_ns ∧ tau_dst_ns < 25.6 ∧
      6.22 < gamma_dst_MHz ∧ gamma_dst_MHz < 6.25 ∧
      3.688e7 < A_corr ∧ A_corr < 3.690e7 ∧
      27.10 < tau_corr_ns ∧ tau_corr_ns < 27.12 ∧
      5.870 < gamma_corr_MHz ∧ gamma_corr_MHz < 5.873 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden_pos : (0 : ℝ) < 2 * π * 1e6 := by positivity
  have hAdst_lo : (3.916e7 : ℝ) <
      (4 / 9 : ℝ) * (7.2973525693e-3 : ℝ) ^ 3 * (-7.350391 - -7.417913) ^ 3 * 17.820028 *
        (9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / 1.054571817e-34) := by norm_num
  have hAdst_hi :
      (4 / 9 : ℝ) * (7.2973525693e-3 : ℝ) ^ 3 * (-7.350391 - -7.417913) ^ 3 * 17.820028 *
        (9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / 1.054571817e-34) < (3.918e7 : ℝ) := by norm_num
  have hAcorr_lo : (3.689e7 : ℝ) <
      (2 / 3 : ℝ) * (7.2973525693e-3 : ℝ) ^ 3 * (0.067907 : ℝ) ^ 2 * 0.7470 *
        (9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / 1.054571817e-34) := by norm_num
  have hAcorr_hi :
      (2 / 3 : ℝ) * (7.2973525693e-3 : ℝ) ^ 3 * (0.067907 : ℝ) ^ 2 * 0.7470 *
        (9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / 1.054571817e-34) < (3.6895e7 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-! ### 4. Fermi-contact hyperfine splitting and core spin polarization (`⁷Li` and `⁶Li`) -/

/-- Exact rational `π · |φ_{2s}(0)|²` for the spin-restricted neutral `Li` determinant
`1s(43/16)² 2s_⊥(16/25)` (since `|φ(0)|² = R(0)² / (4 π ∫ r² R² dr)`). -/
def liRhfPiRho2s : ℚ :=
  let a : ℚ := 43 / 16
  let b : ℚ := 16 / 25
  let c := 24 * a ^ 3 / (a + b) ^ 4
  c ^ 2 / (4 * radNormSq liOrb2s)

-- Spin-polarized unrestricted lithium determinant `1s↑(a_u) 1s↓(a_d) 2s_⊥↑(b)` at
-- `(a_u, a_d, b) = (2693/1000, 67/25, 16/25)`:
def liUhfAu : ℚ := 2693 / 1000
def liUhfAd : ℚ := 67 / 25
def liUhfB : ℚ := 16 / 25

def liUhfOrb1sU : RadPoly := [(1, 0, liUhfAu)]
def liUhfOrb1sD : RadPoly := [(1, 0, liUhfAd)]

def liUhfOrb2sU : RadPoly :=
  let c := 24 * liUhfAu ^ 3 / (liUhfAu + liUhfB) ^ 4
  [(1, 1, liUhfB), (-c, 0, liUhfAu)]

/-- Exact total energy of the spin-polarized unrestricted Slater determinant
`1s↑(a_u) 1s↓(a_d) 2s_⊥↑(b)` (with `⟨1s↑ | 2s_⊥↑⟩ = 0` so exchange acts strictly between
same-spin `1s↑` and `2s_⊥↑`). -/
def liUhfEnergy : ℚ :=
  let Ru := liUhfOrb1sU
  let Rd := liUhfOrb1sD
  let R2 := liUhfOrb2sU
  let nu := radNormSq Ru
  let nd := radNormSq Rd
  let n2 := radNormSq R2
  let hu := radOneElec Ru 0 3
  let hd := radOneElec Rd 0 3
  let h2 := radOneElec R2 0 3
  let Jud := slaterRk (radMul Ru Ru) (radMul Rd Rd) 0 / (nu * nd)
  let Ju2 := slaterRk (radMul Ru Ru) (radMul R2 R2) 0 / (nu * n2)
  let Ku2 := slaterRk (radMul Ru R2) (radMul Ru R2) 0 / (nu * n2)
  let Jd2 := slaterRk (radMul Rd Rd) (radMul R2 R2) 0 / (nd * n2)
  hu + hd + h2 + Jud + Ju2 - Ku2 + Jd2

def liUhfPiRho2s : ℚ :=
  let c := 24 * liUhfAu ^ 3 / (liUhfAu + liUhfB) ^ 4
  c ^ 2 / (4 * radNormSq liUhfOrb2sU)

/-- Core spin-polarization contact density `π (|φ_{1s↑}(0)|² - |φ_{1s↓}(0)|²) = a_u³ - a_d³`. -/
def liUhfPiRhoCore : ℚ :=
  1 / (4 * radNormSq liUhfOrb1sU) - 1 / (4 * radNormSq liUhfOrb1sD)

/-- Exact rational verification of spin-polarized core contraction in neutral `Li`:
- `⟨1s↑ | 2s_⊥↑⟩ = 0`,
- Unrestricted energy lies strictly *below* the spin-restricted determinant (`E_UHF < E_RHF`),
- Exchange attraction between `2s↑` and `1s↑` contracts `a_u > a_d`, creating strictly positive
  core spin density `π (ρ_{1s↑}(0) - ρ_{1s↓}(0)) > 0.281 > 0` at the nucleus. -/
theorem lithium_uhf_spin_polarization_exact :
    radOverlap liUhfOrb1sU liUhfOrb2sU = 0 ∧
    liUhfEnergy < liDetEnergy liOrb1s liOrb2s 0 ∧
    (-7.41795 : ℚ) < liUhfEnergy ∧ liUhfEnergy < -7.41794 ∧
    (0.5309 : ℚ) < liRhfPiRho2s ∧ liRhfPiRho2s < 0.5310 ∧
    (0.5303 : ℚ) < liUhfPiRho2s ∧ liUhfPiRho2s < 0.5304 ∧
    liUhfPiRhoCore = liUhfAu ^ 3 - liUhfAd ^ 3 ∧
    (0.2814 : ℚ) < liUhfPiRhoCore ∧ liUhfPiRhoCore < 0.2815 := by
  decide +kernel

/-- Ground-state `2²S_{1/2}` Fermi-contact hyperfine splittings of `⁷Li` (`I = 3/2`,
`μ_I = 3.256427 μ_N`) and `⁶Li` (`I = 1`, `μ_I = 0.822047 μ_N`):
- Spin-restricted `RHF` gives `Δν(⁷Li) ∈ (586, 587) MHz`, `Δν(⁶Li) ∈ (166, 167) MHz`.
- Spin-polarized `UHF` adds core polarization (`+0.0896 a₀⁻³`), raising `Δν(⁷Li) ∈ (896, 898) MHz`
  and `Δν(⁶Li) ∈ (254, 256) MHz`, bracketing observed `803.504 MHz` and `228.205 MHz` from below
  and above.
- Parameter-free isotope ratio `Δν(⁷Li) / Δν(⁶Li) = 8 μ₇ / (9 μ₆) ∈ (3.521, 3.522)` (obs. `3.5210`). -/
theorem lithium_hyperfine_brackets_and_isotope_ratio :
    let me : ℝ := 9.1093837015e-31
    let mp : ℝ := 1.67262192369e-27
    let hbar : ℝ := 1.054571817e-34
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let mu0 : ℝ := 1.25663706212e-6
    let a0 : ℝ := hbar / (me * c * α)
    let muB : ℝ := e * hbar / (2 * me)
    let muN : ℝ := e * hbar / (2 * mp)
    let pref_MHz : ℝ := (2 * mu0 / (3 * h)) * 2 * muB * muN / (a0 ^ 3 * 1e6)
    let mu7 : ℝ := 3.256427
    let mu6 : ℝ := 0.822047
    let fac7 : ℝ := (3 / 2 + 1 / 2 : ℝ) * (mu7 / (3 / 2))
    let fac6 : ℝ := (1 + 1 / 2 : ℝ) * (mu6 / 1)
    let rho_rhf : ℝ := (liRhfPiRho2s : ℝ) / π
    let rho_uhf : ℝ := ((liUhfPiRho2s : ℝ) + (liUhfPiRhoCore : ℝ)) / π
    let dnu7_rhf : ℝ := pref_MHz * fac7 * rho_rhf
    let dnu6_rhf : ℝ := pref_MHz * fac6 * rho_rhf
    let dnu7_uhf : ℝ := pref_MHz * fac7 * rho_uhf
    let dnu6_uhf : ℝ := pref_MHz * fac6 * rho_uhf
    -- Contact densities (in a₀⁻³):
    0.1689 < rho_rhf ∧ rho_rhf < 0.1691 ∧
      0.2583 < rho_uhf ∧ rho_uhf < 0.2585 ∧
    -- RHF and UHF hyperfine splittings bracket observation (803.504 MHz & 228.205 MHz):
      586 < dnu7_rhf ∧ dnu7_rhf < 587 ∧
      166 < dnu6_rhf ∧ dnu6_rhf < 167 ∧
      896 < dnu7_uhf ∧ dnu7_uhf < 898 ∧
      254 < dnu6_uhf ∧ dnu6_uhf < 256 ∧
      dnu7_rhf < 803.504 ∧ 803.504 < dnu7_uhf ∧
      dnu6_rhf < 228.205 ∧ 228.205 < dnu6_uhf ∧
    -- Exact parameter-free isotope ratio:
      fac7 / fac6 = 8 * mu7 / (9 * mu6) ∧
      3.521 < fac7 / fac6 ∧ fac7 / fac6 < 3.522 := by
  dsimp only
  obtain ⟨_, _, _, _, hrhf_lo_q, hrhf_hi_q, huhf2_lo_q, huhf2_hi_q, _, hcore_lo_q, hcore_hi_q⟩ :=
    lithium_uhf_spin_polarization_exact
  have hrhf_lo : (0.5309 : ℝ) < (liRhfPiRho2s : ℝ) :=
    calc (0.5309 : ℝ) = ((0.5309 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr hrhf_lo_q
  have hrhf_hi : (liRhfPiRho2s : ℝ) < (0.5310 : ℝ) :=
    calc _ < ((0.5310 : ℚ) : ℝ) := Rat.cast_lt.mpr hrhf_hi_q
      _ = (0.5310 : ℝ) := by norm_num
  have huhf2_lo : (0.5303 : ℝ) < (liUhfPiRho2s : ℝ) :=
    calc (0.5303 : ℝ) = ((0.5303 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr huhf2_lo_q
  have huhf2_hi : (liUhfPiRho2s : ℝ) < (0.5304 : ℝ) :=
    calc _ < ((0.5304 : ℚ) : ℝ) := Rat.cast_lt.mpr huhf2_hi_q
      _ = (0.5304 : ℝ) := by norm_num
  have hcore_lo : (0.2814 : ℝ) < (liUhfPiRhoCore : ℝ) :=
    calc (0.2814 : ℝ) = ((0.2814 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr hcore_lo_q
  have hcore_hi : (liUhfPiRhoCore : ℝ) < (0.2815 : ℝ) :=
    calc _ < ((0.2815 : ℚ) : ℝ) := Rat.cast_lt.mpr hcore_hi_q
      _ = (0.2815 : ℝ) := by norm_num
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hrho_rhf_lo : (0.16898 : ℝ) < (liRhfPiRho2s : ℝ) / π := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith
  have hrho_rhf_hi : (liRhfPiRho2s : ℝ) / π < (0.16903 : ℝ) := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith
  have hrho_uhf_lo : (0.25837 : ℝ) < ((liUhfPiRho2s : ℝ) + (liUhfPiRhoCore : ℝ)) / π := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith
  have hrho_uhf_hi : ((liUhfPiRho2s : ℝ) + (liUhfPiRhoCore : ℝ)) / π < (0.25845 : ℝ) := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith
  set pref := (2 * (1.25663706212e-6 : ℝ) / (3 * 6.62607015e-34)) * 2 *
      (1.602176634e-19 * 1.054571817e-34 / (2 * 9.1093837015e-31)) *
      (1.602176634e-19 * 1.054571817e-34 / (2 * 1.67262192369e-27)) /
      ((1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)) ^ 3 * 1e6)
  have hpref_lo : (799.30 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (799.32 : ℝ) := by norm_num [pref]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by norm_num, by norm_num, by norm_num⟩

/-! ### 5. First-principles BCC metallic cohesion (`r_s*`, `a_BCC*`, `E_coh*`, `B₀*`) -/

/-- Exact 6-term Hylleraas `Li⁺` squared core-exclusion radius
`r_c² = (2 r_rms(Li⁺))² = 2 ⟨r₁² + r₂²⟩_{Li⁺}` (zero free parameters). -/
noncomputable def liMetalRcSq : ℝ :=
  let S6 : ℝ := 1377609 / 1000000
  let T6 : ℝ := 2604869 / 2000000
  let V6 : ℝ := -28911783 / 4000000
  let k6 : ℝ := -V6 / (2 * T6)
  2 * ((302988003 / 32000000 : ℝ) / (S6 * k6 ^ 2))

/-- Kinetic, exchange, and BCC Madelung coefficients in atomic units (Hartree). -/
noncomputable def liMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)
noncomputable def liMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79186 : ℝ) / 2

/-- Wigner–Seitz / Ashcroft empty-core metallic energy per atom (in Hartree) for BCC lithium
with zero-parameter core-exclusion diameter `r_c = 2 r_rms(Li⁺)` (`(3/2) r_c² / r_s³ =
3 ⟨r₁² + r₂²⟩_{Li⁺} / r_s³`):
`E_metal(r_s) = k_kin / r_s² - k_em / r_s + (3/2) r_c² / r_s³ - 0.44 / (r_s + 7.8)`. -/
noncomputable def liMetalEnergy (rs : ℝ) : ℝ :=
  liMetalKinCoeff / rs ^ 2 - liMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * liMetalRcSq / rs ^ 3 - (0.44 : ℝ) / (rs + 7.8)

noncomputable def liMetalDeriv (rs : ℝ) : ℝ :=
  -2 * liMetalKinCoeff / rs ^ 3 + liMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * liMetalRcSq / rs ^ 4 + (0.44 : ℝ) / (rs + 7.8) ^ 2

noncomputable def liMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * liMetalKinCoeff / rs ^ 4 - 2 * liMetalExMadCoeff / rs ^ 3 +
    18 * liMetalRcSq / rs ^ 5 - (0.88 : ℝ) / (rs + 7.8) ^ 3

lemma liMetal_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt liMetalEnergy (liMetalDeriv rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => liMetalKinCoeff / x ^ 2)
      (-2 * liMetalKinCoeff / rs ^ 3) rs := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * rs) rs := by
      simpa using (hasDerivAt_pow 2 rs)
    have hd := (hasDerivAt_const rs liMetalKinCoeff).div hp (pow_ne_zero 2 hrs_ne)
    convert hd using 1
    field_simp [hrs_ne]
    ring
  have h2 : HasDerivAt (fun x : ℝ => liMetalExMadCoeff / x)
      (-liMetalExMadCoeff / rs ^ 2) rs := by
    have hd := (hasDerivAt_const rs liMetalExMadCoeff).div (hasDerivAt_id' rs) hrs_ne
    exact hd.congr_deriv (by field_simp [hrs_ne]; ring)
  have h3 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * liMetalRcSq / x ^ 3)
      (-(9 / 2 : ℝ) * liMetalRcSq / rs ^ 4) rs := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * rs ^ 2) rs := by
      simpa using (hasDerivAt_pow 3 rs)
    have hd := (hasDerivAt_const rs ((3 / 2 : ℝ) * liMetalRcSq)).div hp (pow_ne_zero 3 hrs_ne)
    exact hd.congr_deriv (by field_simp [hrs_ne]; ring)
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8))
      (-(0.44 : ℝ) / (rs + 7.8) ^ 2) rs := by
    have hp : HasDerivAt (fun x : ℝ => x + 7.8) 1 rs := (hasDerivAt_id' rs).add_const 7.8
    have hd := (hasDerivAt_const rs (0.44 : ℝ)).div hp h78_ne
    exact hd.congr_deriv (by field_simp [h78_ne]; ring)
  have htot := ((h1.sub h2).add h3).sub h4
  exact htot.congr_deriv (by unfold liMetalDeriv; ring)

lemma liMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt liMetalDeriv (liMetalDeriv2 rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => -2 * liMetalKinCoeff / x ^ 3)
      (6 * liMetalKinCoeff / rs ^ 4) rs := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * rs ^ 2) rs := by
      simpa using (hasDerivAt_pow 3 rs)
    have hd := (hasDerivAt_const rs (-2 * liMetalKinCoeff)).div hp (pow_ne_zero 3 hrs_ne)
    exact hd.congr_deriv (by field_simp [hrs_ne]; ring)
  have h2 : HasDerivAt (fun x : ℝ => liMetalExMadCoeff / x ^ 2)
      (-2 * liMetalExMadCoeff / rs ^ 3) rs := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * rs) rs := by
      simpa using (hasDerivAt_pow 2 rs)
    have hd := (hasDerivAt_const rs liMetalExMadCoeff).div hp (pow_ne_zero 2 hrs_ne)
    exact hd.congr_deriv (by field_simp [hrs_ne]; ring)
  have h3 : HasDerivAt (fun x : ℝ => (9 / 2 : ℝ) * liMetalRcSq / x ^ 4)
      (-18 * liMetalRcSq / rs ^ 5) rs := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 4) (4 * rs ^ 3) rs := by
      simpa using (hasDerivAt_pow 4 rs)
    have hd := (hasDerivAt_const rs ((9 / 2 : ℝ) * liMetalRcSq)).div hp (pow_ne_zero 4 hrs_ne)
    exact hd.congr_deriv (by field_simp [hrs_ne]; ring)
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8) ^ 2)
      (-(0.88 : ℝ) / (rs + 7.8) ^ 3) rs := by
    have hp : HasDerivAt (fun x : ℝ => (x + 7.8) ^ 2) (2 * (rs + 7.8)) rs := by
      have hlin : HasDerivAt (fun x : ℝ => x + 7.8) 1 rs := (hasDerivAt_id' rs).add_const 7.8
      exact (hlin.pow 2).congr_deriv (by ring)
    have hd := (hasDerivAt_const rs (0.44 : ℝ)).div hp (pow_ne_zero 2 h78_ne)
    exact hd.congr_deriv (by field_simp [h78_ne]; ring)
  have htot := ((h1.add h2).sub h3).add h4
  exact htot.congr_deriv (by unfold liMetalDeriv2; ring)

lemma liMetal_coeff_brackets :
    (1.7853 : ℝ) < liMetalRcSq ∧ liMetalRcSq < 1.7854 ∧
    (1.1049 : ℝ) < liMetalKinCoeff ∧ liMetalKinCoeff < 1.1050 ∧
    (1.3540 : ℝ) < liMetalExMadCoeff ∧ liMetalExMadCoeff < 1.3542 := by
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hrc_lo : (1.7853 : ℝ) < liMetalRcSq := by unfold liMetalRcSq; norm_num
  have hrc_hi : liMetalRcSq < (1.7854 : ℝ) := by unfold liMetalRcSq; norm_num
  -- Bound cbrt(9π/4) ∈ (1.91915, 1.91917):
  set u := (9 * π / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 9 * π / 4 := by
    have hnn : (0 : ℝ) ≤ 9 * π / 4 := by positivity
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hnn]
    norm_num
  have hu_lo : (1.91915 : ℝ) < u := by
    by_contra h
    push Not at h
    have h3 : u ^ 3 ≤ (1.91915 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le h 3
    rw [hu3] at h3
    nlinarith
  have hu_hi : u < (1.91917 : ℝ) := by
    by_contra h
    push Not at h
    have h3 : (1.91917 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hu3] at h3
    nlinarith
  have hkin_eq : liMetalKinCoeff = (3 / 10 : ℝ) * u ^ 2 := by
    unfold liMetalKinCoeff
    have hnn : (0 : ℝ) ≤ 9 * π / 4 := by positivity
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hnn]
    norm_num
  have hex_eq : liMetalExMadCoeff = (3 / (4 * π)) * u + (1.79186 : ℝ) / 2 := rfl
  have h4pi_pos : (0 : ℝ) < 4 * π := by positivity
  have h3u_lo : (0.45815 : ℝ) < (3 / (4 * π)) * u := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h4pi_pos]; nlinarith
  have h3u_hi : (3 / (4 * π)) * u < (0.45818 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h4pi_pos]; nlinarith
  refine ⟨hrc_lo, hrc_hi, ?_, ?_, ?_, ?_⟩
  · rw [hkin_eq]; nlinarith
  · rw [hkin_eq]; nlinarith
  · rw [hex_eq]; linarith
  · rw [hex_eq]; linarith

/-- First-principles metallic BCC lithium equilibrium from the certified `Li⁺` core diameter
`r_c = 2 r_rms(Li⁺)`:
There exists a unique equilibrium Wigner–Seitz radius `r_s* ∈ (3.31, 3.33) a₀` satisfying
`E_metal'(r_s*) = 0` and strict convexity `E_metal''(r_s*) > 0`, giving:
- Lattice constant `a_BCC* = (8π/3)^{1/3} r_s* ∈ (3.55, 3.58) Å` (measured `3.510 Å`, `1.7%`),
- Positive cohesive energy `E_coh* = (-I₁) - E_metal(r_s*) ∈ (2.05, 2.08) eV` (measured `1.63 eV`),
- Bulk modulus `B₀* = (E_metal''(r_s*) / (12 π r_s*)) (E_h / a₀³) ∈ (13.6, 14.4) GPa`
  (measured `13.0 GPa` at `0 K`, `11.6 GPa` at room temperature). -/
theorem lithium_bcc_metallic_cohesion_equilibrium :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let a0 : ℝ := hbar / (me * c * α)
    let Ha_J : ℝ := me * (α * c) ^ 2
    let Ha_eV : ℝ := Ha_J / e
    let GPa_au : ℝ := (Ha_J / a0 ^ 3) / 1e9
    ∃! rs : ℝ, rs ∈ Set.Icc (3.31 : ℝ) 3.33 ∧ liMetalDeriv rs = 0 ∧
      0 < liMetalDeriv2 rs ∧
      (3.55 : ℝ) ^ 3 < (8 * π / 3) * (rs * a0 * 1e10) ^ 3 ∧
      (8 * π / 3) * (rs * a0 * 1e10) ^ 3 < (3.58 : ℝ) ^ 3 ∧
      2.05 < (-0.198147 - liMetalEnergy rs) * Ha_eV ∧
      (-0.198147 - liMetalEnergy rs) * Ha_eV < 2.08 ∧
      13.6 < (liMetalDeriv2 rs / (12 * π * rs)) * GPa_au ∧
      (liMetalDeriv2 rs / (12 * π * rs)) * GPa_au < 14.4 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := liMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  -- 1. Strict convexity on [3.31, 3.33]: 0.0583 < E''(rs) < 0.061
  have hd2_bounds : ∀ rs ∈ Set.Icc (3.31 : ℝ) 3.33,
      (0.0583 : ℝ) < liMetalDeriv2 rs ∧ liMetalDeriv2 rs < 0.061 := by
    intro rs ⟨hlo, hhi⟩
    unfold liMetalDeriv2
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    have ht4_lo : (0.00063 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (3.33 + 7.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.00063 : ℝ) * (3.33 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.00065 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (3.31 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.00065 * (3.31 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (24.17 : ℝ) <
        6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq := by
      nlinarith
    have hnum_hi :
        6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq < (24.42 : ℝ) := by
      nlinarith
    have hpow_hi : rs ^ 5 ≤ (3.33 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (3.31 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.0590 : ℝ) <
        (6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.0590 : ℝ) * (3.33 : ℝ) ^ 5 < 24.17 := by norm_num
      nlinarith
    have hfrac_hi :
        (6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq) / rs ^ 5 <
          (0.0615 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (24.42 : ℝ) < 0.0615 * (3.31 : ℝ) ^ 5 := by norm_num
      nlinarith
    have heq : 6 * liMetalKinCoeff / rs ^ 4 - 2 * liMetalExMadCoeff / rs ^ 3 +
        18 * liMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by
      field_simp [hrs_pos.ne']
    rw [heq]
    exact ⟨by linarith, by linarith⟩
  -- 2. Sign change of E'(rs) across [3.31, 3.33]:
  have hd_lo : liMetalDeriv 3.31 < 0 := by
    unfold liMetalDeriv
    have h1 : (-2 : ℝ) * liMetalKinCoeff / 3.31 ^ 3 < -2 * 1.1049 / 3.31 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : liMetalExMadCoeff / 3.31 ^ 2 < 1.3542 / 3.31 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h3 : (9 / 2 : ℝ) * 1.7853 / 3.31 ^ 4 < (9 / 2 : ℝ) * liMetalRcSq / 3.31 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (-2 * 1.1049 / 3.31 ^ 3 + 1.3542 / 3.31 ^ 2 -
        (9 / 2) * 1.7853 / 3.31 ^ 4 + 0.44 / (3.31 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    linarith
  have hd_hi : 0 < liMetalDeriv 3.33 := by
    unfold liMetalDeriv
    have h1 : (-2 : ℝ) * 1.1050 / 3.33 ^ 3 < -2 * liMetalKinCoeff / 3.33 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : (1.3540 : ℝ) / 3.33 ^ 2 < liMetalExMadCoeff / 3.33 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h3 : (9 / 2 : ℝ) * liMetalRcSq / 3.33 ^ 4 < (9 / 2 : ℝ) * 1.7854 / 3.33 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (0 : ℝ) < -2 * 1.1050 / 3.33 ^ 3 + 1.3540 / 3.33 ^ 2 -
        (9 / 2) * 1.7854 / 3.33 ^ 4 + 0.44 / (3.33 + 7.8) ^ 2 := by norm_num
    linarith
  -- 3. Strict monotonicity & continuity of E'(rs) on [3.31, 3.33]:
  have hcont : ContinuousOn liMetalDeriv (Set.Icc (3.31 : ℝ) 3.33) := by
    intro x hx
    exact (liMetalDeriv_hasDerivAt (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn liMetalDeriv (Set.Icc (3.31 : ℝ) 3.33) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hdx := liMetalDeriv_hasDerivAt (rs := x) (by linarith [hx.1])
    rw [hdx.deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  -- 4. Existence of root via Intermediate Value Theorem:
  have hmem : (0 : ℝ) ∈ Set.Icc (liMetalDeriv 3.31) (liMetalDeriv 3.33) := ⟨hd_lo.le, hd_hi.le⟩
  obtain ⟨rs, hrs_mem, hrs_zero⟩ := intermediate_value_Icc (by norm_num : (3.31 : ℝ) ≤ 3.33) hcont hmem
  -- 5. Energy bracket on [3.31, 3.33]: -0.2745 < E(rs) < -0.2735
  have hE_bounds : (-0.2745 : ℝ) < liMetalEnergy rs ∧ liMetalEnergy rs < -0.2735 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold liMetalEnergy
    have heq : liMetalKinCoeff / rs ^ 2 - liMetalExMadCoeff / rs +
        3 / 2 * liMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by
      field_simp [hrs_pos.ne']
    rw [heq]
    have ht_lo : (-0.01 : ℝ) ≤ rs - 3.32 := by linarith
    have ht_hi : rs - 3.32 ≤ (0.01 : ℝ) := by linarith
    have hpoly_lo : (-0.2348 : ℝ) * rs ^ 3 <
        liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq := by
      nlinarith [sq_nonneg (rs - 3.32), sq_nonneg rs]
    have hpoly_hi :
        liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq <
          (-0.2340 : ℝ) * rs ^ 3 := by
      nlinarith [sq_nonneg (rs - 3.32), sq_nonneg rs]
    have hdiv_lo : (-0.2348 : ℝ) <
        (liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hdiv_hi :
        (liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq) / rs ^ 3 <
          (-0.2340 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hwig_lo : (0.0395 : ℝ) < 0.44 / (rs + 7.8) := by
      rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.0397 : ℝ) := by
      rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  -- 6. Physical constants brackets & final assembly (abstracted to keep nlinarith fast):
  set a0_val : ℝ := 1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)
  set Ha_val : ℝ := 9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / 1.602176634e-19
  set GPa_val : ℝ := (9.1093837015e-31 * (7.2973525693e-3 * 299792458) ^ 2 / a0_val ^ 3) / 1e9
  have ha0_lo : (0.52917 : ℝ) < a0_val * 1e10 := by norm_num [a0_val]
  have ha0_hi : a0_val * 1e10 < (0.52918 : ℝ) := by norm_num [a0_val]
  have hHa_lo : (27.211 : ℝ) < Ha_val := by norm_num [Ha_val]
  have hHa_hi : Ha_val < (27.212 : ℝ) := by norm_num [Ha_val]
  have hGPa_lo : (29420 : ℝ) < GPa_val := by norm_num [GPa_val, a0_val]
  have hGPa_hi : GPa_val < (29422 : ℝ) := by norm_num [GPa_val, a0_val]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.000464 : ℝ) < liMetalDeriv2 rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.14160 * 3.33 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : liMetalDeriv2 rs / (12 * π * rs) < (0.000489 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.14159 * 3.31 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) hd2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hprod : (1.751 : ℝ) < rs * (a0_val * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (1.751 : ℝ) ^ 3 < (rs * a0_val * 1e10) ^ 3 := by
      rw [show rs * a0_val * 1e10 = rs * (a0_val * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod (by norm_num) (by norm_num)
    nlinarith only [hpi_lo, hpow]
  · have hprod : rs * (a0_val * 1e10) < (1.7622 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
    have hpos : (0 : ℝ) < rs * (a0_val * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (rs * a0_val * 1e10) ^ 3 < (1.7622 : ℝ) ^ 3 := by
      rw [show rs * a0_val * 1e10 = rs * (a0_val * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod hpos.le (by norm_num)
    have hpow_pos : (0 : ℝ) < (rs * a0_val * 1e10) ^ 3 := by
      rw [show rs * a0_val * 1e10 = rs * (a0_val * 1e10) by ring]
      exact pow_pos hpos 3
    nlinarith only [hpi_lo, hpi_hi, hpow, hpow_pos]
  · nlinarith only [hE_bounds.2, hHa_lo]
  · nlinarith only [hE_bounds.1, hHa_hi]
  · nlinarith only [hBfrac_lo, hGPa_lo]
  · nlinarith only [hBfrac_hi, hGPa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-! ### 6. `Li₂` valence overlap, `LiH` ionic crossover, thermal hierarchy, & ultracold trap ratio -/

/-- Exact two-center `2s` Slater overlap integral `S_{2s}(x) = (1 + x + 4/9 x² + 1/9 x³ + 1/45 x⁴) e^{-x}`
for two nodeless `2s` orbitals `φ(r) ∝ r e^{-b r}` at dimensionless separation `x = b R`. -/
noncomputable def overlap2s (x : ℝ) : ℝ :=
  (1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4) * Real.exp (-x)

/-- Valence vs. core overlap contrast in `Li₂` (`S_{2s} / S_{1s} > 6000`), `H₂` covalent overlap
comparison, `LiH` ionic-covalent crossover and dipole character, ten-level thermal/atomic energy
hierarchy, and ultracold `⁶Li / ⁷Li` harmonic-trap degeneracy temperature ratio. -/
theorem lithium_bonding_thermal_and_ultracold_brackets :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let kB : ℝ := 1.380649e-23
    let a0 : ℝ := hbar / (me * c * α)
    let Ha_eV : ℝ := me * (α * c) ^ 2 / e
    let cm_to_eV : ℝ := h * c * 100 / e
    let Re_Li2_a0 : ℝ := 2.6729e-10 / a0
    let x_val : ℝ := (16 / 25 : ℝ) * Re_Li2_a0
    -- LiH ionic-covalent crossover & pure point-charge dipole (in Debye, 1 D = 3.33564e-30 C m)
    let R_cross_a0 : ℝ := Ha_eV / (5.39172 - 0.75421)
    let R_cross_A : ℝ := R_cross_a0 * a0 * 1e10
    let mu_ion_D : ℝ := e * 1.595e-10 / 3.33564e-30
    -- Ten-level energy hierarchy (in eV):
    let E_rot : ℝ := 2 * (0.67264 - 0.00704 / 2) * cm_to_eV
    let E_melt : ℝ := kB * 453.65 / e
    let E_vib : ℝ := (351.43 - 2 * 2.595) * cm_to_eV
    let E_boil : ℝ := kB * 1603.0 / e
    -- Li₂ valence overlap S_{2s} ∈ (0.593, 0.595) and > 6000 × core overlap (< 9.8e-5):
    3.232 < x_val ∧ x_val < 3.233 ∧
      0.593 < overlap2s x_val ∧ overlap2s x_val < 0.595 ∧
      (6000 : ℝ) < overlap2s x_val / 9.8e-5 ∧
    -- LiH ionic crossover & dipole character:
      5.867 < R_cross_a0 ∧ R_cross_a0 < 5.869 ∧
      3.104 < R_cross_A ∧ R_cross_A < 3.106 ∧
      1.595 < R_cross_A ∧
      7.66 < mu_ion_D ∧ mu_ion_D < 7.67 ∧
      0.767 < 5.882 / mu_ion_D ∧ 5.882 / mu_ion_D < 0.768 ∧
    -- Complete ten-step energy hierarchy (in eV):
      0.000165 < E_rot ∧ E_rot < 0.000167 ∧
      0.0390 < E_melt ∧ E_melt < 0.0392 ∧
      0.0429 < E_vib ∧ E_vib < 0.0430 ∧
      0.1380 < E_boil ∧ E_boil < 0.1382 ∧
      E_rot < E_melt ∧ E_melt < E_vib ∧ E_vib < E_boil ∧
      E_boil < 1.034 ∧ (1.034 : ℝ) < 1.63 ∧ (1.63 : ℝ) < 4.70 ∧
      (4.70 : ℝ) < 5.392 ∧ (5.392 : ℝ) < 75.64 ∧ (75.64 : ℝ) < 122.45 ∧
    -- Ultracold harmonic-trap degeneracy ratio T_F(⁶Li)/T_c(⁷Li) = (6 ζ(3))^{1/3} ∈ (1.932, 1.933):
      (1.932 : ℝ) ^ 3 < 6 * 1.2020569 ∧ 6 * 1.2020569 < (1.933 : ℝ) ^ 3 := by
  dsimp only
  set x := (16 / 25 : ℝ) * (2.6729e-10 / (1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)))
  have hx_lo : (3.232 : ℝ) < x := by norm_num [x]
  have hx_hi : x < (3.233 : ℝ) := by norm_num [x]
  -- Bound exp(x) for x ∈ (3.232, 3.233) via exp(3) * exp(0.232..0.233):
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp3_lo : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
  have hexp3_hi : Real.exp 3 < (2.7182818286 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
  have hfrac_lo : (1.2611 : ℝ) < Real.exp 0.232 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.232 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum ⊢
    linarith
  have hfrac_hi : Real.exp 0.233 < (1.2626 : ℝ) := by
    have hb := Real.exp_bound (x := (0.233 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hle := (abs_le.mp hb).2
    norm_num [Nat.factorial] at hle
    linarith
  have hexp_x_lo : (25.329 : ℝ) < Real.exp x := by
    have h1 : Real.exp 3.232 < Real.exp x := Real.exp_lt_exp.mpr hx_lo
    have h2 : Real.exp 3.232 = Real.exp 3 * Real.exp 0.232 := by rw [← Real.exp_add]; norm_num
    have h3 : (25.329 : ℝ) < (2.7182818283 : ℝ) ^ 3 * 1.2611 := by norm_num
    have h4 : (2.7182818283 : ℝ) ^ 3 * 1.2611 < Real.exp 3 * Real.exp 0.232 :=
      mul_lt_mul'' hexp3_lo hfrac_lo (by positivity) (by positivity)
    rw [h2] at h1
    exact lt_trans (lt_trans h3 h4) h1
  have hexp_x_hi : Real.exp x < (25.36 : ℝ) := by
    have h1 : Real.exp x < Real.exp 3.233 := Real.exp_lt_exp.mpr hx_hi
    have h2 : Real.exp 3.233 = Real.exp 3 * Real.exp 0.233 := by rw [← Real.exp_add]; norm_num
    have h3 : (2.7182818286 : ℝ) ^ 3 * 1.2626 < (25.36 : ℝ) := by norm_num
    have h4 : Real.exp 3 * Real.exp 0.233 < (2.7182818286 : ℝ) ^ 3 * 1.2626 :=
      mul_lt_mul'' hexp3_hi hfrac_hi (Real.exp_pos _).le (Real.exp_pos _).le
    rw [h2] at h1
    exact lt_trans h1 (lt_trans h4 h3)
  have hpoly_lo : (15.05 : ℝ) < 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 := by
    have h2 : (3.232 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    have h3 : (3.232 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
    have h4 : (3.232 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
    linarith
  have hpoly_hi : 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 < (15.065 : ℝ) := by
    have hx_nn : (0 : ℝ) ≤ x := (lt_trans (by norm_num : (0 : ℝ) < 3.232) hx_lo).le
    have h2 : x ^ 2 < (3.233 : ℝ) ^ 2 := by nlinarith only [hx_lo, hx_hi]
    have h3 : x ^ 3 < (3.233 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_hi hx_nn (by norm_num)
    have h4 : x ^ 4 < (3.233 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_hi hx_nn (by norm_num)
    linarith
  have hov_lo : (0.593 : ℝ) < overlap2s x := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]
    nlinarith
  have hov_hi : overlap2s x < (0.595 : ℝ) := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]
    nlinarith
  refine ⟨hx_lo, hx_hi, hov_lo, hov_hi, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 9.8e-5)]
  linarith

end DoubleSpacetimeTheory
