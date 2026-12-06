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

This module extends `DoubleSpacetimeTheory.ElectronShell.LithiumResponse`, reusing the shared
CODATA constants (`li*`), Hylleraas `Li⁺` core moments (`liHyll6r2`), radial Slater primitives
(`radJ`, `radK`, `radFk`, `radGk`, `wilsonOrb2s`), and exponential decomposition helpers
(`lt_exp_of_decomp`, `exp_lt_of_decomp`):

1. **Lithium anion `Li⁻` (`1s² 2s² + 1s² 2p²`, `¹S₀`) and electron affinity.**
2. **Complete `Li II` (`Li⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`) & metastability.**
3. **Radiative lifetime and natural linewidth of neutral `Li` `2²P → 2²S` (`670.78 nm`).**
4. **Fermi-contact hyperfine splitting and exchange-driven core spin polarization (`⁷Li` and `⁶Li`).**
5. **First-principles BCC metallic cohesion (`r_s*`, `a_BCC*`, `E_coh*`, `B₀*`, `E_F*`) from
   the zero-parameter Hylleraas `Li⁺` core rms diameter `r_c = 2 r_rms(Li⁺)`.**
6. **`Li₂` `2s` valence overlap, `LiH` ionic crossover, ten-level thermal-to-atomic energy
   hierarchy, and ultracold `⁶Li / ⁷Li` harmonic-trap degeneracy ratio.**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Lithium anion `Li⁻` (`1s² 2s² + 1s² 2p²`, `¹S₀`) and electron affinity -/

def liAnionOrb2s : RadPoly := wilsonOrb2s liCoreExpQ (1 / 2)
def liAnionOrb2p : RadPoly := [(1, 1, 1 / 2)]

/-- Diagonal energy `H₁₁ = E(1s² 2s²; ¹S₀)` on the unified frozen core `a = 43/16` (`Z = 3`). -/
def liAnionH11 : ℚ :=
  2 * radOneElec liOrb1s 0 3 + 2 * radOneElec liAnionOrb2s 0 3 +
    radJ liOrb1s liOrb1s + 4 * radJ liOrb1s liAnionOrb2s -
    2 * radK liOrb1s liAnionOrb2s 0 + radJ liAnionOrb2s liAnionOrb2s

/-- Diagonal energy `H₂₂ = E(1s² 2p²; ¹S₀)` with exact `p²(¹S)` coupling `F⁰ + (2/5) F²`. -/
def liAnionH22 : ℚ :=
  2 * radOneElec liOrb1s 0 3 + 2 * radOneElec liAnionOrb2p 1 3 +
    radJ liOrb1s liOrb1s + 4 * radJ liOrb1s liAnionOrb2p -
    2 * radK liOrb1s liAnionOrb2p 1 + radFk liAnionOrb2p 0 + (2 / 5 : ℚ) * radFk liAnionOrb2p 2

/-- Exact squared configuration-interaction coupling `H₁₂² = (1/3) [R¹(2s, 2p; 2p, 2s)]²`
between `1s² 2s² (¹S₀)` and `1s² 2p² (¹S₀)`. -/
def liAnionH12Sq : ℚ :=
  (1 / 3 : ℚ) * (radGk liAnionOrb2s liAnionOrb2p 1) ^ 2

/-- Exact rational verification of the `Li⁻` `2 × 2` CI matrix on `1s(43/16)²` (`b_s = b_p = 1/2`),
proving that uncorrelated `1s² 2s²` lies strictly *above* neutral `Li` (`H₁₁ > E_det(Li)`). -/
theorem lithium_anion_ci_exact :
    radOverlap liOrb1s liAnionOrb2s = 0 ∧
    liDetEnergy liOrb1s liOrb2s 0 < liAnionH11 ∧
    (-7.41057 : ℚ) < liAnionH11 ∧ liAnionH11 < -7.41056 ∧
    (-7.26088 : ℚ) < liAnionH22 ∧ liAnionH22 < -7.26087 ∧
    (0.004786 : ℚ) < liAnionH12Sq ∧ liAnionH12Sq < 0.004787 := by
  decide +kernel

/-- Exact `2 × 2` CI binding of `Li⁻` (`¹S₀`) and first-principles electron affinity of lithium:
uncorrelated `1s² 2s²` is unbound by `+0.200 eV`, while `2s² ↔ 2p²` angular correlation binds
`Li⁻` strictly below neutral `Li` with `EA_CI ∈ (0.536, 0.538) eV` (`> 86%` of `0.618049 eV`). -/
theorem lithium_anion_binding_and_affinity :
    let E_Li : ℝ := -7.417913
    let H11 : ℝ := (liAnionH11 : ℝ)
    let H22 : ℝ := (liAnionH22 : ℝ)
    let H12sq : ℝ := (liAnionH12Sq : ℝ)
    let E_CI : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let EA_CI : ℝ := (E_Li - E_CI) * liHa7
    0.199 < (H11 - E_Li) * liHa7 ∧ (H11 - E_Li) * liHa7 < 0.201 ∧
      (-7.4377 : ℝ) < E_CI ∧ E_CI < -7.4376 ∧
      E_CI < E_Li ∧
      0.536 < EA_CI ∧ EA_CI < 0.538 ∧
      0.86 < EA_CI / 0.618049 := by
  dsimp only
  obtain ⟨_, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ :=
    lithium_anion_ci_exact
  have h11_lo := rat_lt_realCast (x := (-7.41057 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-7.41056 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-7.26088 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-7.26087 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.004786 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.004787 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := liHa7_bounds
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
  have hE_lo : (-7.4377 : ℝ) < ((liAnionH11 : ℝ) + (liAnionH22 : ℝ) - Real.sqrt disc) / 2 := by
    linarith
  have hE_hi : ((liAnionH11 : ℝ) + (liAnionH22 : ℝ) - Real.sqrt disc) / 2 < (-7.4376 : ℝ) := by
    linarith
  refine ⟨by nlinarith, by nlinarith, hE_lo, hE_hi, by linarith, by nlinarith, by nlinarith, ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.618049)]
  nlinarith

/-! ### 2. Complete `Li II` (`Li⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`) & metastability -/

def liIonOrb1s (a : ℚ) : RadPoly := [(1, 0, a)]
def liIonOrb2s (a b : ℚ) : RadPoly := [(1, 0, b), (-(a + b) / 3, 1, b)]
def liIonOrb2p (b : ℚ) : RadPoly := [(1, 1, b / 2)]

def liIon1s2sJ (a b : ℚ) : ℚ := radJ (liIonOrb1s a) (liIonOrb2s a b)
def liIon1s2sK (a b : ℚ) : ℚ := radK (liIonOrb1s a) (liIonOrb2s a b) 0
def liIon1s2pJ (a b : ℚ) : ℚ := radJ (liIonOrb1s a) (liIonOrb2p b)
def liIon1s2pK (a b : ℚ) : ℚ := radK (liIonOrb1s a) (liIonOrb2p b) 1

def liIon1s2sEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 3
  let h2 := radOneElec (liIonOrb2s a b) 0 3
  let J := liIon1s2sJ a b
  let K := liIon1s2sK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def liIon1s2pEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 3
  let h2 := radOneElec (liIonOrb2p b) 1 3
  let J := liIon1s2pJ a b
  let K := liIon1s2pK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

/-- Exact `2 × 2` CI matrix for `Li⁺ 2¹S` in `{1s(3)², [1s(3) 2s_⊥(1)]_+}`
(one-electron off-diagonal `h₁₂ = 0` identically at `a = 3`). -/
def liIon21SH11 : ℚ :=
  let R1 := liIonOrb1s 3
  2 * radOneElec R1 0 3 + radJ R1 R1

def liIon21SH22 : ℚ := liIon1s2sEnergy 3 1 true

def liIon21SH12Sq : ℚ :=
  let R1 := liIonOrb1s 3
  let R2 := liIonOrb2s 3 1
  2 * (slaterRk (radMul R1 R1) (radMul R1 R2) 0 ^ 2) / (radNormSq R1 ^ 3 * radNormSq R2)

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

/-- Exact rational variational witnesses for the four lowest excited states of `Li II` (`Li⁺`). -/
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

/-- Strict `Li II` (`Li⁺`) para/ortho level ordering and green optical / EUV wavelengths. -/
theorem lithium_ii_spectrum_ordering_and_wavelengths :
    let E_11S : ℝ := -7.279271
    let E_23S : ℝ := (liIon1s2sEnergy 3 (6 / 5) false : ℝ)
    let H11 : ℝ := (liIon21SH11 : ℝ)
    let H22 : ℝ := (liIon21SH22 : ℝ)
    let H12sq : ℝ := (liIon21SH12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (liIon1s2pEnergy 3 (11 / 5) false : ℝ)
    let E_21P : ℝ := (liIon1s2pEnergy 3 (19 / 10) true : ℝ)
    let E_thr : ℝ := -(9 / 2 : ℝ)
    let lam_green : ℝ := liHcNm / ((E_23P - E_23S) * liHa7)
    let lam_euv : ℝ := liHcNm / ((E_21P - E_11S) * liHa7)
    (-5.0353 : ℝ) < E_21S ∧ E_21S < -5.0352 ∧
      E_11S < E_23S ∧ E_23S < E_21S ∧ E_21S < E_23P ∧ E_23P < E_21P ∧ E_21P < E_thr ∧ E_thr < 0 ∧
      546.3 < lam_green ∧ lam_green < 546.5 ∧
      19.90 < lam_euv ∧ lam_euv < 19.91 := by
  dsimp only
  obtain ⟨_, _, h23S_lo_q, h23S_hi_q, hH11_q, hH22_lo_q, hH22_hi_q, h12_lo_q, h12_hi_q,
      h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ := lithium_ii_excited_variational_exact
  have h23S_lo := rat_lt_realCast (x := (-5.10626 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-5.10625 : ℝ)) (by norm_num)
  have hH11 : (liIon21SH11 : ℝ) = -57 / 8 := by exact_mod_cast hH11_q
  have hH22_lo := rat_lt_realCast (x := (-5.05265 : ℝ)) (by norm_num) hH22_lo_q
  have hH22_hi := realCast_lt_rat hH22_hi_q (x := (-5.05264 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.03629 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.03630 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-5.02286 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-5.02285 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-4.98976 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-4.98975 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := liHa7_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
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
  have hd_green_pos : 0 < ((liIon1s2pEnergy 3 (11 / 5) false : ℝ) -
      (liIon1s2sEnergy 3 (6 / 5) false : ℝ)) * liHa7 := by nlinarith
  have hd_euv_pos : 0 < ((liIon1s2pEnergy 3 (19 / 10) true : ℝ) - (-7.279271 : ℝ)) * liHa7 := by
    nlinarith
  refine ⟨h21S_lo, h21S_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd_green_pos]; nlinarith
  · rw [div_lt_iff₀ hd_green_pos]; nlinarith
  · rw [lt_div_iff₀ hd_euv_pos]; nlinarith
  · rw [div_lt_iff₀ hd_euv_pos]; nlinarith

/-- Algebraic electric-dipole metastability of both `Li⁺ 2³S₁` and `Li⁺ 2¹S₀`. -/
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
and natural linewidth `Γ/(2π) = A/(2π)` of neutral lithium (`2²P → 2²S`, `670.78 nm`). -/
theorem lithium_2p_radiative_lifetime_and_linewidth :
    let omega_au : ℝ := liHaJ / liHbar
    let dE_dst : ℝ := -7.350391 - (-7.417913)
    let dip2_dst : ℝ := 17.820028
    let A_dst : ℝ := (4 / 9 : ℝ) * liAlpha ^ 3 * dE_dst ^ 3 * dip2_dst * omega_au
    let tau_dst_ns : ℝ := 1e9 / A_dst
    let gamma_dst_MHz : ℝ := A_dst / (2 * π * 1e6)
    let dE_nist : ℝ := 0.067907
    let A_corr : ℝ := (2 / 3 : ℝ) * liAlpha ^ 3 * dE_nist ^ 2 * 0.7470 * omega_au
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
      (4 / 9 : ℝ) * liAlpha ^ 3 * (-7.350391 - -7.417913) ^ 3 * 17.820028 * (liHaJ / liHbar) := by norm_num
  have hAdst_hi :
      (4 / 9 : ℝ) * liAlpha ^ 3 * (-7.350391 - -7.417913) ^ 3 * 17.820028 * (liHaJ / liHbar) < (3.918e7 : ℝ) := by norm_num
  have hAcorr_lo : (3.689e7 : ℝ) <
      (2 / 3 : ℝ) * liAlpha ^ 3 * (0.067907 : ℝ) ^ 2 * 0.7470 * (liHaJ / liHbar) := by norm_num
  have hAcorr_hi :
      (2 / 3 : ℝ) * liAlpha ^ 3 * (0.067907 : ℝ) ^ 2 * 0.7470 * (liHaJ / liHbar) < (3.6895e7 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-! ### 4. Fermi-contact hyperfine splitting and core spin polarization (`⁷Li` and `⁶Li`) -/

def liRhfPiRho2s : ℚ :=
  let c := 24 * liCoreExpQ ^ 3 / (liCoreExpQ + 16 / 25) ^ 4
  c ^ 2 / (4 * radNormSq liOrb2s)

def liUhfAu : ℚ := 2693 / 1000
def liUhfAd : ℚ := 67 / 25
def liUhfB : ℚ := 16 / 25

def liUhfOrb1sU : RadPoly := [(1, 0, liUhfAu)]
def liUhfOrb1sD : RadPoly := [(1, 0, liUhfAd)]
def liUhfOrb2sU : RadPoly := wilsonOrb2s liUhfAu liUhfB

/-- Exact total energy of the spin-polarized unrestricted Slater determinant
`1s↑(a_u) 1s↓(a_d) 2s_⊥↑(b)` (`⟨1s↑ | 2s_⊥↑⟩ = 0`). -/
def liUhfEnergy : ℚ :=
  radOneElec liUhfOrb1sU 0 3 + radOneElec liUhfOrb1sD 0 3 + radOneElec liUhfOrb2sU 0 3 +
    radJ liUhfOrb1sU liUhfOrb1sD + radJ liUhfOrb1sU liUhfOrb2sU -
    radK liUhfOrb1sU liUhfOrb2sU 0 + radJ liUhfOrb1sD liUhfOrb2sU

def liUhfPiRho2s : ℚ :=
  let c := 24 * liUhfAu ^ 3 / (liUhfAu + liUhfB) ^ 4
  c ^ 2 / (4 * radNormSq liUhfOrb2sU)

def liUhfPiRhoCore : ℚ :=
  1 / (4 * radNormSq liUhfOrb1sU) - 1 / (4 * radNormSq liUhfOrb1sD)

/-- Exact rational verification of exchange-driven core spin polarization in neutral `Li`:
`E_UHF < E_RHF` and strictly positive core contact spin density `a_u³ - a_d³ > 0.281`. -/
theorem lithium_uhf_spin_polarization_exact :
    radOverlap liUhfOrb1sU liUhfOrb2sU = 0 ∧
    liUhfEnergy < liDetEnergy liOrb1s liOrb2s 0 ∧
    (-7.41795 : ℚ) < liUhfEnergy ∧ liUhfEnergy < -7.41794 ∧
    (0.5309 : ℚ) < liRhfPiRho2s ∧ liRhfPiRho2s < 0.5310 ∧
    (0.5303 : ℚ) < liUhfPiRho2s ∧ liUhfPiRho2s < 0.5304 ∧
    liUhfPiRhoCore = liUhfAu ^ 3 - liUhfAd ^ 3 ∧
    (0.2814 : ℚ) < liUhfPiRhoCore ∧ liUhfPiRhoCore < 0.2815 := by
  decide +kernel

/-- Ground-state `2²S_{1/2}` Fermi-contact hyperfine splittings of `⁷Li` and `⁶Li`
(RHF and UHF bracket observation from below and above) and parameter-free isotope ratio. -/
theorem lithium_hyperfine_brackets_and_isotope_ratio :
    let pref_MHz : ℝ := (2 * liMu0 / (3 * liH)) * 2 * liMuB * liMuN / (liA0 ^ 3 * 1e6)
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
    0.1689 < rho_rhf ∧ rho_rhf < 0.1691 ∧
      0.2583 < rho_uhf ∧ rho_uhf < 0.2585 ∧
      586 < dnu7_rhf ∧ dnu7_rhf < 587 ∧
      166 < dnu6_rhf ∧ dnu6_rhf < 167 ∧
      896 < dnu7_uhf ∧ dnu7_uhf < 898 ∧
      254 < dnu6_uhf ∧ dnu6_uhf < 256 ∧
      dnu7_rhf < 803.504 ∧ 803.504 < dnu7_uhf ∧
      dnu6_rhf < 228.205 ∧ 228.205 < dnu6_uhf ∧
      fac7 / fac6 = 8 * mu7 / (9 * mu6) ∧
      3.521 < fac7 / fac6 ∧ fac7 / fac6 < 3.522 := by
  dsimp only
  obtain ⟨_, _, _, _, hrhf_lo_q, hrhf_hi_q, huhf2_lo_q, huhf2_hi_q, _, hcore_lo_q, hcore_hi_q⟩ :=
    lithium_uhf_spin_polarization_exact
  have hrhf_lo := rat_lt_realCast (x := (0.5309 : ℝ)) (by norm_num) hrhf_lo_q
  have hrhf_hi := realCast_lt_rat hrhf_hi_q (x := (0.5310 : ℝ)) (by norm_num)
  have huhf2_lo := rat_lt_realCast (x := (0.5303 : ℝ)) (by norm_num) huhf2_lo_q
  have huhf2_hi := realCast_lt_rat huhf2_hi_q (x := (0.5304 : ℝ)) (by norm_num)
  have hcore_lo := rat_lt_realCast (x := (0.2814 : ℝ)) (by norm_num) hcore_lo_q
  have hcore_hi := realCast_lt_rat hcore_hi_q (x := (0.2815 : ℝ)) (by norm_num)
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
  set pref := (2 * liMu0 / (3 * liH)) * 2 * liMuB * liMuN / (liA0 ^ 3 * 1e6)
  have hpref_lo : (799.30 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (799.32 : ℝ) := by norm_num [pref]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by norm_num, by norm_num, by norm_num⟩

/-! ### 5. First-principles BCC metallic cohesion (`r_s*`, `a_BCC*`, `E_coh*`, `B₀*`, `E_F*`) -/

/-- Exact 6-term Hylleraas `Li⁺` squared core-exclusion radius
`r_c² = (2 r_rms(Li⁺))² = 2 ⟨r₁² + r₂²⟩_{Li⁺}` (zero free parameters). -/
noncomputable abbrev liMetalRcSq : ℝ := 2 * liHyll6r2

noncomputable def liMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)
noncomputable def liMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79186 : ℝ) / 2

/-- Wigner–Seitz / Ashcroft empty-core metallic energy per atom (in Hartree) for BCC lithium
with zero-parameter core-exclusion diameter `r_c = 2 r_rms(Li⁺)`. -/
noncomputable def liMetalEnergy (rs : ℝ) : ℝ :=
  liMetalKinCoeff / rs ^ 2 - liMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * liMetalRcSq / rs ^ 3 - (0.44 : ℝ) / (rs + 7.8)

noncomputable def liMetalDeriv (rs : ℝ) : ℝ :=
  -2 * liMetalKinCoeff / rs ^ 3 + liMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * liMetalRcSq / rs ^ 4 + (0.44 : ℝ) / (rs + 7.8) ^ 2

noncomputable def liMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * liMetalKinCoeff / rs ^ 4 - 2 * liMetalExMadCoeff / rs ^ 3 +
    18 * liMetalRcSq / rs ^ 5 - (0.88 : ℝ) / (rs + 7.8) ^ 3

private lemma hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {rs : ℝ} (hrs : rs ≠ 0) :
    HasDerivAt (fun x : ℝ => c / x ^ n) (-(n : ℝ) * c / rs ^ (n + 1)) rs := by
  have hp : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * rs ^ (n - 1)) rs := hasDerivAt_pow n rs
  have hd := (hasDerivAt_const rs c).div hp (pow_ne_zero n hrs)
  refine hd.congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hrs]
    ring

lemma liMetal_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt liMetalEnergy (liMetalDeriv rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 := hasDerivAt_const_div_pow liMetalKinCoeff 2 hrs_ne
  have h2 : HasDerivAt (fun x : ℝ => liMetalExMadCoeff / x) (-liMetalExMadCoeff / rs ^ 2) rs :=
    ((hasDerivAt_const rs liMetalExMadCoeff).div (hasDerivAt_id' rs) hrs_ne).congr_deriv
      (by field_simp [hrs_ne]; ring)
  have h3 := hasDerivAt_const_div_pow ((3 / 2 : ℝ) * liMetalRcSq) 3 hrs_ne
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8)) (-(0.44 : ℝ) / (rs + 7.8) ^ 2) rs :=
    ((hasDerivAt_const rs (0.44 : ℝ)).div ((hasDerivAt_id' rs).add_const 7.8) h78_ne).congr_deriv
      (by field_simp [h78_ne]; ring)
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by unfold liMetalDeriv; norm_num; ring)

lemma liMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt liMetalDeriv (liMetalDeriv2 rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 := hasDerivAt_const_div_pow (-2 * liMetalKinCoeff) 3 hrs_ne
  have h2 := hasDerivAt_const_div_pow liMetalExMadCoeff 2 hrs_ne
  have h3 := hasDerivAt_const_div_pow ((9 / 2 : ℝ) * liMetalRcSq) 4 hrs_ne
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8) ^ 2)
      (-(0.88 : ℝ) / (rs + 7.8) ^ 3) rs := by
    have hp : HasDerivAt (fun x : ℝ => (x + 7.8) ^ 2) (2 * (rs + 7.8)) rs :=
      (((hasDerivAt_id' rs).add_const 7.8).pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const rs (0.44 : ℝ)).div hp (pow_ne_zero 2 h78_ne)).congr_deriv
      (by field_simp [h78_ne]; ring)
  exact (((h1.add h2).sub h3).add h4).congr_deriv (by unfold liMetalDeriv2; norm_num; ring)

lemma liMetal_coeff_brackets :
    (1.7853 : ℝ) < liMetalRcSq ∧ liMetalRcSq < 1.7854 ∧
    (1.1049 : ℝ) < liMetalKinCoeff ∧ liMetalKinCoeff < 1.1050 ∧
    (1.3540 : ℝ) < liMetalExMadCoeff ∧ liMetalExMadCoeff < 1.3542 := by
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  set u := (9 * π / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 9 * π / 4 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * π / 4)]; norm_num
  have hu_lo : (1.91915 : ℝ) < u := by
    by_contra h; push Not at h
    have h3 : u ^ 3 ≤ (1.91915 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le h 3
    rw [hu3] at h3; nlinarith
  have hu_hi : u < (1.91917 : ℝ) := by
    by_contra h; push Not at h
    have h3 : (1.91917 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hu3] at h3; nlinarith
  have hkin_eq : liMetalKinCoeff = (3 / 10 : ℝ) * u ^ 2 := by
    unfold liMetalKinCoeff
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * π / 4)]; norm_num
  have h4pi_pos : (0 : ℝ) < 4 * π := by positivity
  have h3u_lo : (0.45815 : ℝ) < (3 / (4 * π)) * u := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h4pi_pos]; nlinarith
  have h3u_hi : (3 / (4 * π)) * u < (0.45818 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h4pi_pos]; nlinarith
  refine ⟨by norm_num, by norm_num, by rw [hkin_eq]; nlinarith, by rw [hkin_eq]; nlinarith,
    by unfold liMetalExMadCoeff; linarith, by unfold liMetalExMadCoeff; linarith⟩

/-- First-principles metallic BCC lithium equilibrium from the certified `Li⁺` core diameter
`r_c = 2 r_rms(Li⁺)`: unique convex minimum `r_s* ∈ (3.31, 3.33) a₀`, deriving
`a_BCC* ∈ (3.55, 3.58) Å`, `E_coh* ∈ (2.05, 2.08) eV`, `B₀* ∈ (13.6, 14.4) GPa`,
and equilibrium Fermi energy `E_F* = (5/3) (k_kin / r_s*²) Ha ∈ (4.51, 4.58) eV`. -/
theorem lithium_bcc_metallic_cohesion_equilibrium :
    let GPa_au : ℝ := (liHaJ / liA0 ^ 3) / 1e9
    ∃! rs : ℝ, rs ∈ Set.Icc (3.31 : ℝ) 3.33 ∧ liMetalDeriv rs = 0 ∧
      0 < liMetalDeriv2 rs ∧
      (3.55 : ℝ) ^ 3 < (8 * π / 3) * (rs * liA0 * 1e10) ^ 3 ∧
      (8 * π / 3) * (rs * liA0 * 1e10) ^ 3 < (3.58 : ℝ) ^ 3 ∧
      2.05 < (-0.198147 - liMetalEnergy rs) * liHaInf ∧
      (-0.198147 - liMetalEnergy rs) * liHaInf < 2.08 ∧
      13.6 < (liMetalDeriv2 rs / (12 * π * rs)) * GPa_au ∧
      (liMetalDeriv2 rs / (12 * π * rs)) * GPa_au < 14.4 ∧
      4.51 < ((5 / 3 : ℝ) * liMetalKinCoeff / rs ^ 2) * liHaInf ∧
      ((5 / 3 : ℝ) * liMetalKinCoeff / rs ^ 2) * liHaInf < 4.58 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := liMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd2_bounds : ∀ rs ∈ Set.Icc (3.31 : ℝ) 3.33,
      (0.0583 : ℝ) < liMetalDeriv2 rs ∧ liMetalDeriv2 rs < 0.061 := by
    intro rs ⟨hlo, hhi⟩
    unfold liMetalDeriv2
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    have ht4_lo : (0.00063 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (3.33 + 7.8 : ℝ) ^ 3 := pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.00063 : ℝ) * (3.33 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.00065 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (3.31 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.00065 * (3.31 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (24.17 : ℝ) <
        6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq := by nlinarith
    have hnum_hi :
        6 * liMetalKinCoeff * rs - 2 * liMetalExMadCoeff * rs ^ 2 + 18 * liMetalRcSq < (24.42 : ℝ) := by nlinarith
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
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith, by linarith⟩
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
  have hcont : ContinuousOn liMetalDeriv (Set.Icc (3.31 : ℝ) 3.33) :=
    fun x hx => (liMetalDeriv_hasDerivAt (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn liMetalDeriv (Set.Icc (3.31 : ℝ) 3.33) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(liMetalDeriv_hasDerivAt (rs := x) (by linarith [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (3.31 : ℝ) ≤ 3.33) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.2745 : ℝ) < liMetalEnergy rs ∧ liMetalEnergy rs < -0.2735 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold liMetalEnergy
    have heq : liMetalKinCoeff / rs ^ 2 - liMetalExMadCoeff / rs +
        3 / 2 * liMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (liMetalKinCoeff * rs - liMetalExMadCoeff * rs ^ 2 + 3 / 2 * liMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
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
    have hwig_lo : (0.0395 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.0397 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  set a0_val : ℝ := liA0
  set Ha_val : ℝ := liHaInf
  set GPa_val : ℝ := (liHaJ / liA0 ^ 3) / 1e9
  have ⟨ha0_lo, ha0_hi⟩ : (0.52917 : ℝ) < a0_val * 1e10 ∧ a0_val * 1e10 < 0.52918 := liA0_A_bounds
  have ⟨hHa_lo, hHa_hi⟩ : (27.211 : ℝ) < Ha_val ∧ Ha_val < 27.212 := liHaInf_bounds
  have hGPa_lo : (29420 : ℝ) < GPa_val := by norm_num [GPa_val]
  have hGPa_hi : GPa_val < (29422 : ℝ) := by norm_num [GPa_val]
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
  have hEF_lo : (0.1660 : ℝ) < (5 / 3 : ℝ) * liMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * liMetalKinCoeff / rs ^ 2 < (0.1682 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) hd2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
  · nlinarith only [hEF_lo, hHa_lo]
  · nlinarith only [hEF_hi, hHa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-! ### 6. `Li₂` valence overlap, `LiH` ionic crossover, thermal hierarchy, & ultracold trap ratio -/

/-- Exact two-center `2s` Slater overlap integral
`S_{2s}(x) = (1 + x + 4/9 x² + 1/9 x³ + 1/45 x⁴) e^{-x}`. -/
noncomputable def overlap2s (x : ℝ) : ℝ :=
  (1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4) * Real.exp (-x)

/-- Valence vs. core overlap contrast in `Li₂` (`S_{2s} / S_{1s} > 6000`), `LiH` ionic-covalent
crossover and dipole character, ten-level thermal-to-atomic energy hierarchy, and ultracold
`⁶Li / ⁷Li` harmonic-trap degeneracy temperature ratio. -/
theorem lithium_bonding_thermal_and_ultracold_brackets :
    let cm_to_eV : ℝ := liH * liC * 100 / liE
    let Re_Li2_a0 : ℝ := 2.6729e-10 / liA0
    let x_val : ℝ := (16 / 25 : ℝ) * Re_Li2_a0
    let R_cross_a0 : ℝ := liHaInf / (5.39172 - 0.75421)
    let R_cross_A : ℝ := R_cross_a0 * liA0 * 1e10
    let mu_ion_D : ℝ := liE * 1.595e-10 / 3.33564e-30
    let E_rot : ℝ := 2 * (0.67264 - 0.00704 / 2) * cm_to_eV
    let E_melt : ℝ := liKB * 453.65 / liE
    let E_vib : ℝ := (351.43 - 2 * 2.595) * cm_to_eV
    let E_boil : ℝ := liKB * 1603.0 / liE
    3.232 < x_val ∧ x_val < 3.233 ∧
      0.593 < overlap2s x_val ∧ overlap2s x_val < 0.595 ∧
      (6000 : ℝ) < overlap2s x_val / 9.8e-5 ∧
      5.867 < R_cross_a0 ∧ R_cross_a0 < 5.869 ∧
      3.104 < R_cross_A ∧ R_cross_A < 3.106 ∧
      1.595 < R_cross_A ∧
      7.66 < mu_ion_D ∧ mu_ion_D < 7.67 ∧
      0.767 < 5.882 / mu_ion_D ∧ 5.882 / mu_ion_D < 0.768 ∧
      0.000165 < E_rot ∧ E_rot < 0.000167 ∧
      0.0390 < E_melt ∧ E_melt < 0.0392 ∧
      0.0429 < E_vib ∧ E_vib < 0.0430 ∧
      0.1380 < E_boil ∧ E_boil < 0.1382 ∧
      E_rot < E_melt ∧ E_melt < E_vib ∧ E_vib < E_boil ∧
      E_boil < 1.034 ∧ (1.034 : ℝ) < 1.63 ∧ (1.63 : ℝ) < 4.70 ∧
      (4.70 : ℝ) < 5.392 ∧ (5.392 : ℝ) < 75.64 ∧ (75.64 : ℝ) < 122.45 ∧
      (1.932 : ℝ) ^ 3 < 6 * 1.2020569 ∧ 6 * 1.2020569 < (1.933 : ℝ) ^ 3 := by
  dsimp only
  set x := (16 / 25 : ℝ) * (2.6729e-10 / liA0)
  have hx_lo : (3.232 : ℝ) < x := by norm_num [x]
  have hx_hi : x < (3.233 : ℝ) := by norm_num [x]
  have hfrac_lo : (1.2611 : ℝ) < Real.exp 0.232 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.232 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum ⊢; linarith
  have hfrac_hi : Real.exp 0.233 < (1.2626 : ℝ) := by
    have hb := Real.exp_bound (x := (0.233 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hle := (abs_le.mp hb).2; norm_num [Nat.factorial] at hle; linarith
  have hexp_x_lo : (25.329 : ℝ) < Real.exp x :=
    lt_exp_of_decomp 3 (by linarith) (by norm_num) hfrac_lo (by norm_num)
  have hexp_x_hi : Real.exp x < (25.36 : ℝ) :=
    exp_lt_of_decomp 3 (by linarith) hfrac_hi (by norm_num)
  have hpoly_lo : (15.05 : ℝ) <
      1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 := by
    have h2 : (3.232 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    have h3 : (3.232 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
    have h4 : (3.232 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
    linarith
  have hpoly_hi :
      1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 < (15.065 : ℝ) := by
    have hx_nn : (0 : ℝ) ≤ x := (lt_trans (by norm_num : (0 : ℝ) < 3.232) hx_lo).le
    have h2 : x ^ 2 < (3.233 : ℝ) ^ 2 := by nlinarith only [hx_lo, hx_hi]
    have h3 : x ^ 3 < (3.233 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_hi hx_nn (by norm_num)
    have h4 : x ^ 4 < (3.233 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_hi hx_nn (by norm_num)
    linarith
  have hov_lo : (0.593 : ℝ) < overlap2s x := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]; nlinarith
  have hov_hi : overlap2s x < (0.595 : ℝ) := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]; nlinarith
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
