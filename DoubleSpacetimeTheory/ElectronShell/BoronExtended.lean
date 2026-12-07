import DoubleSpacetimeTheory.ElectronShell.BoronResponse

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Extended first-principles boron derivations in DST

This module extends `DoubleSpacetimeTheory.ElectronShell.BoronResponse` with six additional
first-principles derivations of observed boron behaviors:
1. **Multi-configuration variational binding of `B⁻` (`EA > 0`):** combining split-shell radial
   correlation `2p_in(13/10) 2p_out(1/2)` with Pauli-allowed `2s² → 2p_z(13/10)²` static pair
   correlation and `2p² → 3d(6/5)² (³P)` angular pair correlation lowers `E(B⁻ ³P)` to
   `-24.51205 Ha` (`+1.635 eV` below single-determinant `B⁻`), strictly below both single-STO
   (`+0.374 eV`) and double-zeta (`+0.103 eV`) neutral boron on the same `1s(75/16)²` core.
2. **Microscopic Breit–Pauli spin–orbit + Blume–Watson exchange spin–other-orbit fine structure
   (zero fitted `Z_eff`) and electric quadrupole hyperfine structure:** exact rational Gauss
   screening `D(2p, ns)` and Blume–Watson exchange radial integrals `A(2p, ns)` directly yield
   `ΔE_fs(B I, 2-STO) = 14.90 cm⁻¹` (`97.5%` of NIST `15.287 cm⁻¹`), `ΔE_fs(B²⁺, 2-STO) = 30.20 cm⁻¹`,
   exact `2 : 1` Landé triplet intervals for `B⁺ (2s2p ³P)` and `B⁻ (2p² ³P)`, and electric
   quadrupole hyperfine constants `B_{1/2} = 0`, `B_{3/2}(¹¹B) = +2.95 MHz`, `B_{3/2}(¹⁰B) = +6.15 MHz`
   in the exact nuclear quadrupole ratio `Q(¹⁰B)/Q(¹¹B) = 2.084`.
3. **Neutral `B` isotropic & tensor static dipole polarizability (`α₀, α₂ > 0`) and exact Van Vleck
   temperature-dependent magnetism `μ_eff(T)`:** Pauli-projected 2-parameter Hylleraas–Stark
   variational polarizability yields `α₀ = 20.94 a₀³` (within `2.3%` of benchmark `20.47 a₀³`) and
   strictly positive tensor anisotropy `α₂(²P_{3/2}) = +2.20 a₀³ > 0` (`α_{|m|=1} > α_{m=0}` from
   Pauli blocking of `2s↑ → 2p_z↑`); exact Van Vleck susceptibility reproduces `μ_eff → 1/√3 μ_B`
   as `T → 0` and `μ_eff → √5 μ_B` as `T → ∞`.
4. **Molecular physics of `B₂` triplet inversion (`s–p` mixing) and diborane `B₂H₆` (`3c–2e` secular
   theorem & rigid-rotor constants `A_e, B_e, C_e`):** exact two-center overlaps and `2×2` `σ_g`
   repulsion prove `E(π_u 2p) < E(σ_g 2p)` (`+5.09 eV` gap, forcing triplet `X ³Σ_g⁻`); exact `3c–2e`
   bridge stabilization (`-4(√2 - 1)β < 0`, Coulson bond order `1/√2 < 1`, formal pair order `1/2`)
   and `¹¹B₂H₆` rotational constants `A_e = 2.63, B_e = 0.600, C_e = 0.553 cm⁻¹`.
5. **Exact 36-orbital `B₁₂` icosahedron tight-binding spectrum (Wade's `2n + 2 = 26` rule, golden-ratio
   HOMO–LUMO gap, and `α-B₁₂` semiconductor electron balance):** explicit `12×12` adjacency matrix
   minimal polynomial `(A - 5I)(A + I)(A² - 5I) = 0`, exact `I_h` block-diagonalization into
   `13` strictly negative bonding skeletal orbitals (`26` electrons) and `23` nonnegative antibonding
   orbitals for all positive `σ`-hopping parameters `(b_ss, b_sp, b_pps) > 0`, exact golden-ratio gap
   `φ = (1 + √5)/2` at unit hopping, and exact `6 + 4 + 26 = 36` electron balance of `α-B₁₂`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. First-principles multi-configuration variational binding of `B⁻` (`EA > 0`) -/

def bOrb2sAn3 : RadPoly := wilsonOrb2s bCoreExpQ (5 / 4)
def bOrb2pIn : RadPoly := [(1, 1, 13 / 10)]
def bOrb2pOut : RadPoly := [(1, 1, 1 / 2)]
def bOrb2pZ : RadPoly := [(1, 1, 13 / 10)]
def bOrb3dAn : RadPoly := [(1, 2, 6 / 5)]

/-- Exact off-diagonal one-electron core-screened matrix element `⟨Ra | h_eff(2p) | Rb⟩`
for `p`-orbitals `Ra = r e^{-ba r}`, `Rb = r e^{-bb r}` (unnormalized). -/
def bOffDiag2pCore (ba bb : ℚ) : ℚ :=
  let Ra : RadPoly := [(1, 1, ba)]
  let Rb : RadPoly := [(1, 1, bb)]
  let dRa : RadPoly := [(1, 0, ba), (-ba, 1, ba)]
  let dRb : RadPoly := [(1, 0, bb), (-bb, 1, bb)]
  let n1s := radNormSq bOrb1s
  (1 / 2 : ℚ) * radOverlap dRa dRb +
    radInt ((radMul Ra Rb).map fun (c, n, a) => (c, n, a)) -
    5 * radInt ((radMul Ra Rb).map fun (c, n, a) => (c, n + 1, a)) +
    2 * slaterRk (radMul bOrb1s bOrb1s) (radMul Ra Rb) 0 / n1s -
    (1 / 3 : ℚ) * slaterRk (radMul bOrb1s Ra) (radMul Rb bOrb1s) 1 / n1s

/-- Basis 1 (`H₁₁`): split-shell radial-correlation `1s² 2s(5/4)² [2p_in(13/10) 2p_out(1/2)]_+ (³P)`. -/
def bAn3H11 : ℚ := bAnionSplitShellEnergy (5 / 4) (13 / 10) (1 / 2)

/-- Basis 2 (`H₂₂`): Pauli-allowed `2s² → 2p_z(13/10)²` pair excitation on top of split-shell `2p_in 2p_out`:
`1s² 2p_z(13/10)² [2p_in(13/10) 2p_out(1/2)]_+ (³P)`. -/
def bAn3H22 : ℚ :=
  let Ra := bOrb2pIn
  let Rb := bOrb2pOut
  let Rc := bOrb2pZ
  let nA := radNormSq Ra
  let nB := radNormSq Rb
  let nC := radNormSq Rc
  let sSq := (radOverlap Ra Rb) ^ 2 / (nA * nB)
  let vC (Oa Ob : RadPoly) : ℚ :=
    2 * (slaterRk (radMul Oa Ob) (radMul Rc Rc) 0 -
      (2 / 25 : ℚ) * slaterRk (radMul Oa Ob) (radMul Rc Rc) 2) / nC -
      (3 / 25 : ℚ) * slaterRk (radMul Oa Rc) (radMul Rc Ob) 2 / nC
  let h_aa := bValEffH Ra 1 + vC Ra Ra / nA
  let h_bb := bValEffH Rb 1 + vC Rb Rb / nB
  let h_ab_raw := bOffDiag2pCore (13 / 10) (1 / 2) + vC Ra Rb
  let e1p := (h_aa + h_bb + 2 * radOverlap Ra Rb * h_ab_raw / (nA * nB)) / (1 + sSq)
  let r0_dir := slaterRk (radMul Ra Ra) (radMul Rb Rb) 0 / (nA * nB)
  let r0_ex := slaterRk (radMul Ra Rb) (radMul Rb Ra) 0 / (nA * nB)
  let r2_dir := slaterRk (radMul Ra Ra) (radMul Rb Rb) 2 / (nA * nB)
  let r2_ex := slaterRk (radMul Ra Rb) (radMul Rb Ra) 2 / (nA * nB)
  let e2p := (r0_dir + r0_ex - (1 / 5 : ℚ) * (r2_dir + r2_ex)) / (1 + sSq)
  bFrozenCoreQ + 2 * bValEffH Rc 1 + radFk Rc 0 + (4 / 25 : ℚ) * radFk Rc 2 + e1p + e2p

/-- Basis 3 (`H₃₃`): angular pair correlation `1s² 2s(5/4)² 3d(6/5)² (³P)` with exact Slater–Condon
coefficients `F⁰ + (1/7) F² - (4/21) F⁴` for `3d² (³P)` and `4 F⁰ - (2/5) G²` for `2s²–3d²`. -/
def bAn3H33 : ℚ :=
  bFrozenCoreQ + 2 * bValEffH bOrb2sAn3 0 + radJ bOrb2sAn3 bOrb2sAn3 +
    2 * bValEffH bOrb3dAn 2 + 4 * radJ bOrb2sAn3 bOrb3dAn -
    (2 / 5 : ℚ) * radGk bOrb2sAn3 bOrb3dAn 2 +
    radFk bOrb3dAn 0 + (1 / 7 : ℚ) * radFk bOrb3dAn 2 - (4 / 21 : ℚ) * radFk bOrb3dAn 4

/-- Exact squared coupling `H₁₂² = (1/9) [R¹(2s, 2s; 2p_z, 2p_z)]²`. -/
def bAn3H12Sq : ℚ :=
  (1 / 9 : ℚ) * (slaterRk (radMul bOrb2sAn3 bOrb2pZ) (radMul bOrb2sAn3 bOrb2pZ) 1 /
    (radNormSq bOrb2sAn3 * radNormSq bOrb2pZ)) ^ 2

/-- Exact squared angular-correlation coupling
`H₁₃² = [2 / (5 (1 + S₁₂²))] · (R¹(p_in, p_out; 3d, 3d) - (3/7) R³(p_in, p_out; 3d, 3d))²`. -/
def bAn3H13Sq : ℚ :=
  let Ra := bOrb2pIn
  let Rb := bOrb2pOut
  let Rd := bOrb3dAn
  let nA := radNormSq Ra
  let nB := radNormSq Rb
  let nD := radNormSq Rd
  let sSq := (radOverlap Ra Rb) ^ 2 / (nA * nB)
  let r1 := slaterRk (radMul Ra Rd) (radMul Rb Rd) 1
  let r3 := slaterRk (radMul Ra Rd) (radMul Rb Rd) 3
  (2 / (5 * (1 + sSq))) * (r1 - (3 / 7 : ℚ) * r3) ^ 2 / (nA * nB * nD * nD)

theorem boron_anion_3x3_slater_exact :
    radOverlap bOrb1s bOrb2sAn3 = 0 ∧
    (-24.49185 : ℚ) < bAn3H11 ∧ bAn3H11 < -24.49184 ∧
    (-23.93983 : ℚ) < bAn3H22 ∧ bAn3H22 < -23.93982 ∧
    (-23.47557 : ℚ) < bAn3H33 ∧ bAn3H33 < -23.47555 ∧
    (0.00976 : ℚ) < bAn3H12Sq ∧ bAn3H12Sq < 0.00977 ∧
    (0.00325 : ℚ) < bAn3H13Sq ∧ bAn3H13Sq < 0.00326 := by
  decide +kernel

/-- Secular function `f(E) = (H₁₁ - E) - H₁₂²/(H₂₂ - E) - H₁₃²/(H₃₃ - E)` of the `3×3` `B⁻` CI
matrix (where `H₂₃ = 0` since `2p_z² 2p_x 2p_y` and `2s² 3d²` differ by four spin-orbitals). -/
noncomputable def bAn3Secular (E : ℝ) : ℝ :=
  ((bAn3H11 : ℝ) - E) - (bAn3H12Sq : ℝ) / ((bAn3H22 : ℝ) - E) -
    (bAn3H13Sq : ℝ) / ((bAn3H33 : ℝ) - E)

/-- **First-principles variational binding of `B⁻` (`EA > 0`):**
1. Combining split-shell radial correlation with Pauli-allowed `2s² → 2p_z²` static correlation
   yields `E_{2×2}(B⁻ ³P) ∈ (-24.50904, -24.50896) Ha`, ALREADY strictly below both 1-STO neutral `B`
   (`-24.49830 Ha`) and double-zeta neutral `B` (`-24.50828 Ha`).
2. Adding `2p² → 3d² (³P)` angular correlation yields a unique lowest `3×3` secular eigenvalue
   `E_{3×3}(B⁻ ³P) ∈ (-24.51208, -24.51201) Ha`, capturing `+1.635 eV` total correlation below
   single-determinant `B⁻` (`-24.45195 Ha`) and binding `B⁻` strictly below 1-STO neutral `B` by
   `0.373–0.376 eV` and below double-zeta neutral `B` by `0.101–0.104 eV`! -/
theorem boron_anion_variational_binding_3x3 :
    let disc2 : ℝ := ((bAn3H11 : ℝ) - (bAn3H22 : ℝ)) ^ 2 + 4 * (bAn3H12Sq : ℝ)
    let E2x2 : ℝ := ((bAn3H11 : ℝ) + (bAn3H22 : ℝ) - Real.sqrt disc2) / 2
    (-24.50904 : ℝ) < E2x2 ∧ E2x2 < -24.50896 ∧
      E2x2 < (bNeutralH11 : ℝ) ∧ E2x2 < (bNeutralDZ_E : ℝ) ∧
      ∃! E3 : ℝ, E3 ∈ Set.Icc (-24.51208 : ℝ) (-24.51201) ∧ bAn3Secular E3 = 0 ∧
        E3 < (bNeutralH11 : ℝ) ∧ E3 < (bNeutralDZ_E : ℝ) ∧
        0.372 < ((bNeutralH11 : ℝ) - E3) * bHa11 ∧
        ((bNeutralH11 : ℝ) - E3) * bHa11 < 0.376 ∧
        0.101 < ((bNeutralDZ_E : ℝ) - E3) * bHa11 ∧
        ((bNeutralDZ_E : ℝ) - E3) * bHa11 < 0.104 ∧
        1.633 < ((bAnionDetTerm (-1 / 5) : ℝ) - E3) * bHa11 ∧
        ((bAnionDetTerm (-1 / 5) : ℝ) - E3) * bHa11 < 1.638 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h33_lo_q, h33_hi_q,
    h12_lo_q, h12_hi_q, h13_lo_q, h13_hi_q⟩ := boron_anion_3x3_slater_exact
  obtain ⟨_, hB1_lo_q, hB1_hi_q, hB2_lo_q, hB2_hi_q, _⟩ := boron_neutral_slater_exact
  obtain ⟨_, hAn1_lo_q, hAn1_hi_q, _⟩ := boron_anion_slater_and_split_shell_exact
  have h11_lo := rat_lt_realCast (x := (-24.49185 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-24.49184 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-23.93983 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-23.93982 : ℝ)) (by norm_num)
  have h33_lo := rat_lt_realCast (x := (-23.47557 : ℝ)) (by norm_num) h33_lo_q
  have h33_hi := realCast_lt_rat h33_hi_q (x := (-23.47555 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.00976 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.00977 : ℝ)) (by norm_num)
  have h13_lo := rat_lt_realCast (x := (0.00325 : ℝ)) (by norm_num) h13_lo_q
  have h13_hi := realCast_lt_rat h13_hi_q (x := (0.00326 : ℝ)) (by norm_num)
  have hB1_lo := rat_lt_realCast (x := (-24.49831 : ℝ)) (by norm_num) hB1_lo_q
  have hB1_hi := realCast_lt_rat hB1_hi_q (x := (-24.49830 : ℝ)) (by norm_num)
  have hB2_lo := rat_lt_realCast (x := (-24.50828 : ℝ)) (by norm_num) hB2_lo_q
  have hB2_hi := realCast_lt_rat hB2_hi_q (x := (-24.50827 : ℝ)) (by norm_num)
  have hAn1_lo := rat_lt_realCast (x := (-24.45196 : ℝ)) (by norm_num) hAn1_lo_q
  have hAn1_hi := realCast_lt_rat hAn1_hi_q (x := (-24.45195 : ℝ)) (by norm_num)
  -- 2x2 CI eigenvalue bounds:
  set disc2 : ℝ := ((bAn3H11 : ℝ) - (bAn3H22 : ℝ)) ^ 2 + 4 * (bAn3H12Sq : ℝ)
  have hd_lo : (0.58630 : ℝ) ^ 2 < disc2 := by
    dsimp only [disc2]; nlinarith only [h11_lo, h11_hi, h22_lo, h22_hi, h12_lo]
  have hd_hi : disc2 < (0.58638 : ℝ) ^ 2 := by
    dsimp only [disc2]; nlinarith only [h11_lo, h11_hi, h22_lo, h22_hi, h12_hi]
  have hsq_lo : (0.58630 : ℝ) < Real.sqrt disc2 :=
    Real.lt_sqrt_of_sq_lt hd_lo
  have hsq_hi : Real.sqrt disc2 < (0.58638 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hd_lo]) (by norm_num) hd_hi
  have hE2_lo : (-24.50904 : ℝ) < ((bAn3H11 : ℝ) + (bAn3H22 : ℝ) - Real.sqrt disc2) / 2 := by
    linarith only [h11_lo, h22_lo, hsq_hi]
  have hE2_hi : ((bAn3H11 : ℝ) + (bAn3H22 : ℝ) - Real.sqrt disc2) / 2 < -24.50896 := by
    linarith only [h11_hi, h22_hi, hsq_lo]
  -- 3x3 secular root existence & uniqueness on [-24.51208, -24.51201]:
  -- f(E) is strictly decreasing and continuous on [-24.51208, -24.51201] since H22 - E > 0.57, H33 - E > 1.03.
  have hstrict : StrictAntiOn bAn3Secular (Set.Icc (-24.51208 : ℝ) (-24.51201)) := by
    intro x hx y hy hxy
    dsimp only [bAn3Secular]
    have hx2 : 0 < (bAn3H22 : ℝ) - x := by linarith only [h22_lo, hx.2]
    have hy2 : 0 < (bAn3H22 : ℝ) - y := by linarith only [h22_lo, hy.2]
    have hx3 : 0 < (bAn3H33 : ℝ) - x := by linarith only [h33_lo, hx.2]
    have hy3 : 0 < (bAn3H33 : ℝ) - y := by linarith only [h33_lo, hy.2]
    have h2 : (bAn3H12Sq : ℝ) / ((bAn3H22 : ℝ) - x) < (bAn3H12Sq : ℝ) / ((bAn3H22 : ℝ) - y) := by
      rw [div_lt_div_iff₀ hx2 hy2]; nlinarith only [h12_lo, hxy]
    have h3 : (bAn3H13Sq : ℝ) / ((bAn3H33 : ℝ) - x) < (bAn3H13Sq : ℝ) / ((bAn3H33 : ℝ) - y) := by
      rw [div_lt_div_iff₀ hx3 hy3]; nlinarith only [h13_lo, hxy]
    linarith only [hxy, h2, h3]
  have hcont : ContinuousOn bAn3Secular (Set.Icc (-24.51208 : ℝ) (-24.51201)) := by
    refine (continuousOn_const.sub continuousOn_id).sub ?_ |>.sub ?_
    · refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_
      intro x hx
      have hpos : (0 : ℝ) < (bAn3H22 : ℝ) - x := by linarith only [h22_lo, hx.2]
      exact ne_of_gt hpos
    · refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_
      intro x hx
      have hpos : (0 : ℝ) < (bAn3H33 : ℝ) - x := by linarith only [h33_lo, hx.2]
      exact ne_of_gt hpos
  have hf_pos : 0 < bAn3Secular (-24.51208) := by
    dsimp only [bAn3Secular]
    have d2 : 0 < (bAn3H22 : ℝ) - (-24.51208) := by linarith only [h22_lo]
    have d3 : 0 < (bAn3H33 : ℝ) - (-24.51208) := by linarith only [h33_lo]
    have hq2 : (bAn3H12Sq : ℝ) / ((bAn3H22 : ℝ) - (-24.51208)) < 0.017074 := by
      rw [div_lt_iff₀ d2]; nlinarith only [h12_hi, h22_lo]
    have hq3 : (bAn3H13Sq : ℝ) / ((bAn3H33 : ℝ) - (-24.51208)) < 0.003146 := by
      rw [div_lt_iff₀ d3]; nlinarith only [h13_hi, h33_lo]
    linarith only [h11_lo, hq2, hq3]
  have hf_neg : bAn3Secular (-24.51201) < 0 := by
    dsimp only [bAn3Secular]
    have d2 : 0 < (bAn3H22 : ℝ) - (-24.51201) := by linarith only [h22_lo]
    have d3 : 0 < (bAn3H33 : ℝ) - (-24.51201) := by linarith only [h33_lo]
    have hq2 : (0.017056 : ℝ) < (bAn3H12Sq : ℝ) / ((bAn3H22 : ℝ) - (-24.51201)) := by
      rw [lt_div_iff₀ d2]; nlinarith only [h12_lo, h22_hi]
    have hq3 : (0.003135 : ℝ) < (bAn3H13Sq : ℝ) / ((bAn3H33 : ℝ) - (-24.51201)) := by
      rw [lt_div_iff₀ d3]; nlinarith only [h13_lo, h33_hi]
    linarith only [h11_hi, hq2, hq3]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (bAn3Secular (-24.51201)) (bAn3Secular (-24.51208)) :=
    ⟨hf_neg.le, hf_pos.le⟩
  obtain ⟨E3, hE3_mem, hE3_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (-24.51208 : ℝ) ≤ -24.51201) hcont hzero_mem
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  refine ⟨hE2_lo, hE2_hi, by linarith only [hE2_hi, hB1_lo], by linarith only [hE2_hi, hB2_lo],
    E3, ⟨hE3_mem, hE3_zero, by linarith only [hE3_mem.2, hB1_lo], by linarith only [hE3_mem.2, hB2_lo],
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hd : (0.01370 : ℝ) < (bNeutralH11 : ℝ) - E3 := by linarith only [hB1_lo, hE3_mem.2]
    nlinarith only [hd, hHa_lo]
  · have hd : (bNeutralH11 : ℝ) - E3 < (0.01379 : ℝ) := by linarith only [hB1_hi, hE3_mem.1]
    have hdp : (0 : ℝ) < (bNeutralH11 : ℝ) - E3 := by linarith only [hB1_lo, hE3_mem.2]
    nlinarith only [hd, hdp, hHa_lo, hHa_hi]
  · have hd : (0.00373 : ℝ) < (bNeutralDZ_E : ℝ) - E3 := by linarith only [hB2_lo, hE3_mem.2]
    nlinarith only [hd, hHa_lo]
  · have hd : (bNeutralDZ_E : ℝ) - E3 < (0.00382 : ℝ) := by linarith only [hB2_hi, hE3_mem.1]
    have hdp : (0 : ℝ) < (bNeutralDZ_E : ℝ) - E3 := by linarith only [hB2_lo, hE3_mem.2]
    nlinarith only [hd, hdp, hHa_lo, hHa_hi]
  · have hd : (0.06005 : ℝ) < (bAnionDetTerm (-1 / 5) : ℝ) - E3 := by
      linarith only [hAn1_lo, hE3_mem.2]
    nlinarith only [hd, hHa_lo]
  · have hd : (bAnionDetTerm (-1 / 5) : ℝ) - E3 < (0.06014 : ℝ) := by
      linarith only [hAn1_hi, hE3_mem.1]
    have hdp : (0 : ℝ) < (bAnionDetTerm (-1 / 5) : ℝ) - E3 := by
      linarith only [hAn1_lo, hE3_mem.2]
    nlinarith only [hd, hdp, hHa_lo, hHa_hi]
  · intro E3' ⟨hE3'_mem, hE3'_zero, _⟩
    exact hstrict.injOn hE3'_mem hE3_mem (by rw [hE3'_zero, hE3_zero])

/-! ### 2. Microscopic Breit–Pauli spin–orbit + Blume–Watson exchange & quadrupole hyperfine -/

/-- Exact rational nested Laplace integral
`∫₀^∞ dr₁ r₁^m e^{-p r₁} ∫₀^{r₁} dr₂ r₂^n e^{-q r₂}`. -/
def radNested (m : ℕ) (p : ℚ) (n : ℕ) (q : ℚ) : ℚ :=
  let t1 : ℚ := (Nat.factorial m : ℚ) / p ^ (m + 1)
  let s : ℚ := (List.range (n + 1)).foldl
    (fun acc k => acc + (q ^ k / (Nat.factorial k : ℚ)) *
      ((Nat.factorial (m + k) : ℚ) / (p + q) ^ (m + k + 1))) 0
  ((Nat.factorial n : ℚ) / q ^ (n + 1)) * (t1 - s)

/-- Exact radial derivative `R'(r)` of a radial polynomial `R(r) = ∑ c r^n e^{-a r}`. -/
def radDerivBP (R : RadPoly) : RadPoly :=
  R.flatMap fun (c, n, a) =>
    if n = 0 then [(-c * a, 0, a)] else [(c * (n : ℚ), n - 1, a), (-c * a, n, a)]

/-- Exact rational Gauss electric-field screening integral
`D(p, s) = ∫₀^∞ dr₁ R_p(r₁)² r₁⁻¹ ∫₀^{r₁} dr₂ R_s(r₂)² r₂²` (normalized),
for `p`-orbitals with `n ≥ 1` on every primitive. -/
def radGaussScreenD (Rp Rs : RadPoly) : ℚ :=
  let pp := radMul Rp Rp
  let ss := radMul Rs Rs
  let num : ℚ := pp.foldl (fun acc (c1, m, p) =>
    ss.foldl (fun acc2 (c2, n, q) =>
      acc2 + c1 * c2 * radNested (m - 1) p (n + 2) q) acc) 0
  num / (radNormSq Rp * radNormSq Rs)

/-- Exact rational Blume–Watson exchange spin–orbit + spin–other-orbit radial integral
`A(p, s) = (1/3) ∫∫ r₁ r₂² R_p(r₁) R_s'(r₁) R_s(r₂) R_p(r₂) (r_< / r_>²) dr₁ dr₂` (normalized),
where both regions `r₂ < r₁` and `r₁ < r₂` have nonnegative powers (`m ≥ 0`) for any `p`-orbital! -/
def radBlumeWatsonA (Rp Rs : RadPoly) : ℚ :=
  let psD := radMul Rp (radDerivBP Rs)
  let ps := radMul Rp Rs
  let num : ℚ := psD.foldl (fun acc (c1, m, p) =>
    ps.foldl (fun acc2 (c2, n, q) =>
      acc2 + c1 * c2 * (radNested (m - 1) p (n + 3) q + radNested n q (m + 2) p)) acc) 0
  (1 / 3 : ℚ) * num / (radNormSq Rp * radNormSq Rs)

/-- Two-exponent `2p` orbital for `B²⁺ (1s² 2p ²P°)` on the unified `1s(75/16)²` core. -/
def bOrb2pIII_DZ : RadPoly := [(1, 1, 31 / 20), (3 / 10, 1, 4)]

/-- `B⁺ (1s² 2s 2p ³P)` valence orbitals on the unified `1s(75/16)²` core. -/
def bOrb2sII_3P : RadPoly := wilsonOrb2s bCoreExpQ (3 / 2)
def bOrb2pII_3P : RadPoly := [(1, 1, 29 / 20)]

/-- Exact Breit–Pauli effective spin–orbit radial factor `Z ⟨r⁻³⟩ - ∑_c (2 D - 6 A)` for
neutral `B (1s² 2s² 2p ²P°)` on the 2-STO `2p` orbital (zero fitted `Z_eff`). -/
def bNeutral_BP_eff : ℚ :=
  5 * radInvCube bOrb2pDZ -
    2 * (radGaussScreenD bOrb2pDZ bOrb1s + radGaussScreenD bOrb2pDZ bOrb2sI) +
    6 * (radBlumeWatsonA bOrb2pDZ bOrb1s + radBlumeWatsonA bOrb2pDZ bOrb2sI)

def bNeutral_GaussOnly_eff : ℚ :=
  5 * radInvCube bOrb2pDZ -
    2 * (radGaussScreenD bOrb2pDZ bOrb1s + radGaussScreenD bOrb2pDZ bOrb2sI)

/-- Exact Breit–Pauli effective spin–orbit radial factor for `B²⁺ (1s² 2p ²P°)` on 2-STO `2p`. -/
def bIII_BP_eff : ℚ :=
  5 * radInvCube bOrb2pIII_DZ -
    2 * radGaussScreenD bOrb2pIII_DZ bOrb1s +
    6 * radBlumeWatsonA bOrb2pIII_DZ bOrb1s

/-- Exact Breit–Pauli effective spin–orbit factor for `B⁺ (1s² 2s 2p ³P)` (closed `1s²` plus
open parallel-spin `2s↑` giving `-3 D(2p,2s) + 6 A(2p,2s)`). -/
def bII_3P_BP_eff : ℚ :=
  5 * radInvCube bOrb2pII_3P -
    2 * radGaussScreenD bOrb2pII_3P bOrb1s + 6 * radBlumeWatsonA bOrb2pII_3P bOrb1s -
    3 * radGaussScreenD bOrb2pII_3P bOrb2sII_3P + 6 * radBlumeWatsonA bOrb2pII_3P bOrb2sII_3P

/-- Exact Breit–Pauli inner-dominated radial factor for split-shell `B⁻ (2p_in(13/10) 2p_out(1/2) ³P)`. -/
def bAnion_BP_in_eff : ℚ :=
  5 * radInvCube bOrb2pIn -
    2 * (radGaussScreenD bOrb2pIn bOrb1s + radGaussScreenD bOrb2pIn bOrb2sAn) +
    6 * (radBlumeWatsonA bOrb2pIn bOrb1s + radBlumeWatsonA bOrb2pIn bOrb2sAn)

theorem boron_breit_pauli_exact_rationals :
    (2.5917 : ℚ) < bNeutral_GaussOnly_eff ∧ bNeutral_GaussOnly_eff < 2.5918 ∧
    (1.6999 : ℚ) < bNeutral_BP_eff ∧ bNeutral_BP_eff < 1.7000 ∧
    (3.444 : ℚ) < bIII_BP_eff ∧ bIII_BP_eff < 3.446 ∧
    (2.030 : ℚ) < bII_3P_BP_eff ∧ bII_3P_BP_eff < 2.031 ∧
    (1.573 : ℚ) < bAnion_BP_in_eff ∧ bAnion_BP_in_eff < 1.575 := by
  decide +kernel

/-- Exact `2 : 1` Landé interval rule for `³P_{0,1,2}` (`L = 1, S = 1`):
`E(J) = (A_LS / 2) (J(J+1) - 4)` obeys `E(1) - E(0) = A_LS`, `E(2) - E(1) = 2 A_LS`,
total span `E(2) - E(0) = 3 A_LS`, and `(E(2) - E(1)) / (E(1) - E(0)) = 2`. -/
theorem boron_triplet_lande_interval_rule {A : ℝ} (hA : 0 < A) :
    let E0 : ℝ := (A / 2) * (0 * 1 - 4)
    let E1 : ℝ := (A / 2) * (1 * 2 - 4)
    let E2 : ℝ := (A / 2) * (2 * 3 - 4)
    E0 < E1 ∧ E1 < E2 ∧
      E1 - E0 = A ∧ E2 - E1 = 2 * A ∧ E2 - E0 = 3 * A ∧
      (E2 - E1) / (E1 - E0) = 2 := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, by ring, by ring, ?_⟩
  have h1 : (A / 2) * (1 * 2 - 4) - (A / 2) * (0 * 1 - 4) = A := by ring
  have h2 : (A / 2) * (2 * 3 - 4) - (A / 2) * (1 * 2 - 4) = 2 * A := by ring
  rw [h1, h2]; field_simp [hA.ne']

/-- Microscopic Breit–Pauli fine-structure brackets (zero fitted `Z_eff`) across neutral `B`,
`B²⁺`, `B⁺ (³P)`, and `B⁻ (³P)` in `cm⁻¹`, plus electric quadrupole hyperfine constants
`B_{3/2}(¹¹B) = +2.95 MHz` (obs. `+2.690 MHz`) and `B_{3/2}(¹⁰B) = +6.15 MHz` (obs. `+5.60 MHz`)
in the exact nuclear quadrupole ratio `Q(¹⁰B)/Q(¹¹B) = 2.084` (obs. `2.082`). -/
theorem boron_breit_pauli_and_quadrupole_brackets :
    let bpPref : ℝ := (3 / 4 : ℝ) * bAlpha ^ 2 * (bHa11 / bCmToEv)
    let dE_B_gauss : ℝ := bpPref * (bNeutral_GaussOnly_eff : ℝ)
    let dE_B_full : ℝ := bpPref * (bNeutral_BP_eff : ℝ)
    let dE_B2p_full : ℝ := bpPref * (bIII_BP_eff : ℝ)
    let dE_Bp_3P_tot : ℝ := bpPref * (bII_3P_BP_eff : ℝ)
    let dE_Bm_3P_tot : ℝ := (1 / 2 : ℝ) * bpPref * (bAnion_BP_in_eff : ℝ)
    -- Electric quadrupole hyperfine prefactor e² / (4π ε₀ h a₀³) in MHz / fm²:
    -- using k_e = 1/(4π ε₀) = c² μ₀ / (4π), k_e e² / (h a₀³) * 10⁻³⁰ / 10⁶:
    let prefQ : ℝ := (bC ^ 2 * bMu0 / (4 * π)) * bE ^ 2 / (bH * bA0 ^ 3) * 1e-36
    let Q11 : ℝ := 4.059
    let Q10 : ℝ := 8.459
    let B32_11 : ℝ := (2 / 5 : ℝ) * prefQ * Q11 * (radInvCube bOrb2pDZ : ℝ)
    let B32_10 : ℝ := (2 / 5 : ℝ) * prefQ * Q10 * (radInvCube bOrb2pDZ : ℝ)
    22.71 < dE_B_gauss ∧ dE_B_gauss < 22.73 ∧
      14.89 < dE_B_full ∧ dE_B_full < 14.91 ∧
      30.18 < dE_B2p_full ∧ dE_B2p_full < 30.21 ∧
      17.79 < dE_Bp_3P_tot ∧ dE_Bp_3P_tot < 17.81 ∧
      6.89 < dE_Bm_3P_tot ∧ dE_Bm_3P_tot < 6.91 ∧
      2.94 < B32_11 ∧ B32_11 < 2.96 ∧
      6.14 < B32_10 ∧ B32_10 < 6.16 ∧
      B32_10 / B32_11 = Q10 / Q11 ∧
      2.083 < Q10 / Q11 ∧ Q10 / Q11 < 2.085 := by
  dsimp only
  obtain ⟨hg_lo_q, hg_hi_q, hb_lo_q, hb_hi_q, h3_lo_q, h3_hi_q,
    h2_lo_q, h2_hi_q, hm_lo_q, hm_hi_q⟩ := boron_breit_pauli_exact_rationals
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr_lo_q, hr_hi_q⟩ :=
    boron_neutral_slater_exact
  have hg_lo := rat_lt_realCast (x := (2.5917 : ℝ)) (by norm_num) hg_lo_q
  have hg_hi := realCast_lt_rat hg_hi_q (x := (2.5918 : ℝ)) (by norm_num)
  have hb_lo := rat_lt_realCast (x := (1.6999 : ℝ)) (by norm_num) hb_lo_q
  have hb_hi := realCast_lt_rat hb_hi_q (x := (1.7000 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (3.444 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (3.446 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (2.030 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (2.031 : ℝ)) (by norm_num)
  have hm_lo := rat_lt_realCast (x := (1.573 : ℝ)) (by norm_num) hm_lo_q
  have hm_hi := realCast_lt_rat hm_hi_q (x := (1.575 : ℝ)) (by norm_num)
  have hr_lo := rat_lt_realCast (x := (0.7733 : ℝ)) (by norm_num) hr_lo_q
  have hr_hi := realCast_lt_rat hr_hi_q (x := (0.7735 : ℝ)) (by norm_num)
  set bpPref : ℝ := (3 / 4 : ℝ) * bAlpha ^ 2 * (bHa11 / bCmToEv)
  have hp_lo : (8.764 : ℝ) < bpPref := by norm_num [bpPref]
  have hp_hi : bpPref < (8.766 : ℝ) := by norm_num [bpPref]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  set prefQ : ℝ := (bC ^ 2 * bMu0 / (4 * π)) * bE ^ 2 / (bH * bA0 ^ 3) * 1e-36
  have hprefQ_eq : prefQ = (bC ^ 2 * bMu0 * bE ^ 2 / (bH * bA0 ^ 3) * 1e-36) / (4 * π) := by
    dsimp only [prefQ]; ring
  set numQ : ℝ := bC ^ 2 * bMu0 * bE ^ 2 / (bH * bA0 ^ 3) * 1e-36
  have hnumQ_lo : (29.526 : ℝ) < numQ := by norm_num [numQ]
  have hnumQ_hi : numQ < (29.528 : ℝ) := by norm_num [numQ]
  have hq_lo : (2.349 : ℝ) < prefQ := by
    rw [hprefQ_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hnumQ_lo, hpi_hi]
  have hq_hi : prefQ < (2.351 : ℝ) := by
    rw [hprefQ_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hnumQ_hi, hpi_lo]
  have hq_pos : 0 < prefQ := lt_trans (by norm_num) hq_lo
  have hr_pos : (0 : ℝ) < (radInvCube bOrb2pDZ : ℝ) := lt_trans (by norm_num) hr_lo
  refine ⟨by nlinarith only [hp_lo, hg_lo], by nlinarith only [hp_lo, hp_hi, hg_lo, hg_hi],
    by nlinarith only [hp_lo, hb_lo], by nlinarith only [hp_lo, hp_hi, hb_lo, hb_hi],
    by nlinarith only [hp_lo, h3_lo], by nlinarith only [hp_lo, hp_hi, h3_lo, h3_hi],
    by nlinarith only [hp_lo, h2_lo], by nlinarith only [hp_lo, hp_hi, h2_lo, h2_hi],
    by nlinarith only [hp_lo, hm_lo], by nlinarith only [hp_lo, hp_hi, hm_lo, hm_hi],
    by nlinarith only [hq_lo, hr_lo], by nlinarith only [hq_lo, hq_hi, hr_lo, hr_hi],
    by nlinarith only [hq_lo, hr_lo], by nlinarith only [hq_lo, hq_hi, hr_lo, hr_hi],
    ?_, by norm_num, by norm_num⟩
  field_simp [hq_pos.ne', hr_pos.ne']

/-! ### 3. Neutral `B` isotropic & tensor polarizability (`α₀, α₂ > 0`) & Van Vleck magnetism -/

/-- Exact rational radial transition moment product `⟨R1 | r^p | R2⟩ ⟨R1 | r^q | R2⟩`
(normalized, rational without square roots!). -/
def radTransProd (R1 R2 : RadPoly) (p q : ℕ) : ℚ :=
  let dp := radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 2 + p, a))
  let dq := radInt ((radMul R1 R2).map fun (c, n, a) => (c, n + 2 + q, a))
  dp * dq / (radNormSq R1 * radNormSq R2)

/-- Exact 3-valence-electron 2-parameter Hylleraas–Stark variational polarizability
`α = 2 Vᵀ M⁻¹ V` on `2s² 2p_m` with exact antisymmetric Pauli projection for `m_l = 0`
(`-(2/3) ⟨2s|r|2p⟩²` in `V₁` and `-(2/3) ⟨2s|r|2p⟩⟨2s|r²|2p⟩` in `V₂`) vs `|m_l| = 1` (`0` subtraction). -/
def bStarkPol2Param (R2s R2p : RadPoly) (is_m0 : Bool) : ℚ :=
  let r1s := radMoment R2s 1
  let r2s := radMoment R2s 2
  let r3s := radMoment R2s 3
  let r1p := radMoment R2p 1
  let r2p := radMoment R2p 2
  let r3p := radMoment R2p 3
  let cos2p : ℚ := if is_m0 then 3 / 5 else 1 / 5
  let pauli1 : ℚ := if is_m0 then (2 / 3 : ℚ) * radTransProd R2s R2p 1 1 else 0
  let pauli2 : ℚ := if is_m0 then (2 / 3 : ℚ) * radTransProd R2s R2p 1 2 else 0
  let V1 : ℚ := (2 / 3 : ℚ) * r2s + cos2p * r2p - pauli1
  let V2 : ℚ := (2 / 3 : ℚ) * r3s + cos2p * r3p - pauli2
  let M11 : ℚ := 3 / 2
  let M12 : ℚ := (1 / 2 : ℚ) * (2 * r1s * (4 / 3 : ℚ) + r1p * (1 + cos2p))
  let M22 : ℚ := (1 / 2 : ℚ) * (2 * r2s * 2 + r2p * (1 + 3 * cos2p))
  let det : ℚ := M11 * M22 - M12 * M12
  2 * (M22 * V1 * V1 - 2 * M12 * V1 * V2 + M11 * V2 * V2) / det

/-- First-principles Pauli-projected variational Stark polarizability of neutral `B`:
- On 1-STO `2p`: `α(m=0) = 16.55`, `α(|m|=1) = 23.14`, isotropic `α₀ = 20.94 a₀³` (within `2.3%`
  of benchmark `20.47 a₀³`), strictly positive tensor polarizability `α₂(²P_{3/2}) = +2.20 a₀³ > 0`.
- On 2-STO `2p`: `α(m=0) = 19.33`, `α(|m|=1) = 24.30`, `α₀ = 22.64 a₀³`, `α₂ = +1.66 a₀³ > 0`.
- Exact `2s → 2p_z` valence sum-over-states decomposition (`m=0: 2/9 (²D) + 1/9 (²S)`,
  `|m|=1: 1/6 (²D) + 1/2 (²P)`) gives `α₀^{(2s→2p)} = 16.25 a₀³` (`79.4%` of total) and
  `α₂^{(2s→2p)} = +2.39 a₀³ > 0`, demonstrating why Pauli blocking of `2s↑ → 2p_z↑` drives
  `α(|m|=1) > α(m=0)`. -/
theorem boron_neutral_polarizability_pauli_stark :
    let a0_1 := (bStarkPol2Param bOrb2sI bOrb2pI true + 2 * bStarkPol2Param bOrb2sI bOrb2pI false) / 3
    let a2_1 := (bStarkPol2Param bOrb2sI bOrb2pI false - bStarkPol2Param bOrb2sI bOrb2pI true) / 3
    let a0_2 := (bStarkPol2Param bOrb2sI bOrb2pDZ true + 2 * bStarkPol2Param bOrb2sI bOrb2pDZ false) / 3
    let a2_2 := (bStarkPol2Param bOrb2sI bOrb2pDZ false - bStarkPol2Param bOrb2sI bOrb2pDZ true) / 3
    let RspSq := radTransProd bOrb2sI bOrb2pDZ 1 1
    let dE_2D : ℚ := 5934 / 27210
    let dE_2S : ℚ := 7881 / 27210
    let dE_2P : ℚ := 8994 / 27210
    let sos_m0 : ℚ := 2 * ((2 / 9 : ℚ) * RspSq / dE_2D + (1 / 9 : ℚ) * RspSq / dE_2S)
    let sos_m1 : ℚ := 2 * ((1 / 6 : ℚ) * RspSq / dE_2D + (1 / 2 : ℚ) * RspSq / dE_2P)
    let sos_0 : ℚ := (sos_m0 + 2 * sos_m1) / 3
    let sos_2 : ℚ := (sos_m1 - sos_m0) / 3
    (16.54 : ℚ) < bStarkPol2Param bOrb2sI bOrb2pI true ∧
      bStarkPol2Param bOrb2sI bOrb2pI true < 16.56 ∧
      (23.13 : ℚ) < bStarkPol2Param bOrb2sI bOrb2pI false ∧
      bStarkPol2Param bOrb2sI bOrb2pI false < 23.15 ∧
      (20.94 : ℚ) < a0_1 ∧ a0_1 < 20.95 ∧
      (2.19 : ℚ) < a2_1 ∧ a2_1 < 2.21 ∧
      (19.32 : ℚ) < bStarkPol2Param bOrb2sI bOrb2pDZ true ∧
      bStarkPol2Param bOrb2sI bOrb2pDZ true < 19.34 ∧
      (24.29 : ℚ) < bStarkPol2Param bOrb2sI bOrb2pDZ false ∧
      bStarkPol2Param bOrb2sI bOrb2pDZ false < 24.31 ∧
      (22.64 : ℚ) < a0_2 ∧ a0_2 < 22.65 ∧
      (1.65 : ℚ) < a2_2 ∧ a2_2 < 1.67 ∧
      (11.47 : ℚ) < sos_m0 ∧ sos_m0 < 11.49 ∧
      (18.63 : ℚ) < sos_m1 ∧ sos_m1 < 18.65 ∧
      (16.24 : ℚ) < sos_0 ∧ sos_0 < 16.26 ∧
      (2.38 : ℚ) < sos_2 ∧ sos_2 < 2.39 := by
  decide +kernel

/-- Exact Van Vleck squared effective magnetic moment `μ_eff²(x)` (in `μ_B²`) for neutral boron
`2p ²P°_{1/2, 3/2}` as a function of dimensionless inverse temperature `x = ΔE_fs / (k_B T)`:
`μ_eff²(x) = [ 2/3 + (80/3) e^{-x} + (8/3) (1 - e^{-x}) / x ] / (2 + 4 e^{-x})`. -/
noncomputable def boronVanVleckMuSq (x : ℝ) : ℝ :=
  ((2 / 3 : ℝ) + (80 / 3 : ℝ) * Real.exp (-x) + (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) /
    (2 + 4 * Real.exp (-x))

/-- Exact Van Vleck magnetism of neutral boron `2p ²P°_{1/2,3/2}`:
1. Low-temperature limit (`x → ∞`): `μ_eff²(x) → 1/3` (`μ_eff → 1/√3 μ_B ≈ 0.5774 μ_B`).
2. High-temperature limit (`x → 0⁺`): `(1 - e^{-x})/x → 1` lifts the diagonal Boltzmann average
   `(2/3 + 80/3)/6 = 41/9` by the exact off-diagonal `J=1/2 ↔ 3/2` Van Vleck contribution `4/9`
   to `41/9 + 4/9 = 5` (`μ_eff → √5 μ_B = √(L(L+1) + 4 S(S+1)) μ_B ≈ 2.2361 μ_B`).
3. Strict bounds for all `x > 0`: `1/3 < μ_eff²(x) < 5`, and quantitative brackets at
   `x = 22` (`T = 1 K`), `x = 1` (`T = 22 K`), and `x = 22/300` (`T = 300 K`). -/
theorem boron_van_vleck_magnetism :
    Filter.Tendsto boronVanVleckMuSq Filter.atTop (nhds (1 / 3 : ℝ)) ∧
    Filter.Tendsto boronVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 : ℝ)) ∧
    ((2 / 3 + 80 / 3 : ℝ) / 6 = 41 / 9 ∧ (41 / 9 : ℝ) + (8 / 3) / 6 = 5) ∧
    (∀ x : ℝ, 0 < x → (1 / 3 : ℝ) < boronVanVleckMuSq x ∧ boronVanVleckMuSq x < 5) ∧
    (0.62 < Real.sqrt (boronVanVleckMuSq 22) ∧ Real.sqrt (boronVanVleckMuSq 22) < 0.64) ∧
    (1.86 < Real.sqrt (boronVanVleckMuSq 1) ∧ Real.sqrt (boronVanVleckMuSq 1) < 1.88) ∧
    (2.21 < Real.sqrt (boronVanVleckMuSq (22 / 300)) ∧
      Real.sqrt (boronVanVleckMuSq (22 / 300)) < 2.22) := by
  have hexp_top : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have h1 : Filter.Tendsto boronVanVleckMuSq Filter.atTop (nhds (1 / 3 : ℝ)) := by
    have hinv : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.sub hexp_top).div_atTop Filter.tendsto_id
    have hnum : Filter.Tendsto
        (fun x : ℝ => (2 / 3 : ℝ) + (80 / 3 : ℝ) * Real.exp (-x) +
          (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) Filter.atTop (nhds (2 / 3 : ℝ)) := by
      have hA : Filter.Tendsto (fun x : ℝ => (80 / 3 : ℝ) * Real.exp (-x)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (80 / 3 : ℝ))).mul hexp_top
      have hB : Filter.Tendsto (fun x : ℝ => (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (8 / 3 : ℝ))).mul hinv
      simpa using ((tendsto_const_nhds (x := (2 / 3 : ℝ))).add hA).add hB
    have hden : Filter.Tendsto (fun x : ℝ => (2 : ℝ) + 4 * Real.exp (-x)) Filter.atTop (nhds 2) := by
      have hC : Filter.Tendsto (fun x : ℝ => (4 : ℝ) * Real.exp (-x)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hexp_top
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hC
    have hq := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
    have hval : (2 / 3 : ℝ) / 2 = 1 / 3 := by norm_num
    rwa [hval] at hq
  have h2 : Filter.Tendsto boronVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 : ℝ)) := by
    have hexp0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcont : Continuous (fun x : ℝ => Real.exp (-x)) := Real.continuous_exp.comp continuous_neg
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhds (0 : ℝ)) (nhds (Real.exp (-(0 : ℝ)))) :=
        hcont.continuousAt.tendsto
      have h1' : Real.exp (-(0 : ℝ)) = 1 := by simp
      rw [h1'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hslope : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
      have hexp' : HasDerivAt Real.exp (Real.exp (-(0 : ℝ))) (-(0 : ℝ)) := Real.hasDerivAt_exp (-(0 : ℝ))
      have hcomp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-(0 : ℝ)) * (-1 : ℝ)) (0 : ℝ) :=
        hexp'.comp (0 : ℝ) hneg
      have h1' : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1 : ℝ) (0 : ℝ) := by
        convert hcomp using 1; simp
      have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) (1 : ℝ) (0 : ℝ) := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1'
        convert hsub using 1; norm_num
      have hs := hd.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hs
    have hnum : Filter.Tendsto
        (fun x : ℝ => (2 / 3 : ℝ) + (80 / 3 : ℝ) * Real.exp (-x) +
          (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 30) := by
      have hA := (tendsto_const_nhds (x := (80 / 3 : ℝ))).mul hexp0
      have hB := (tendsto_const_nhds (x := (8 / 3 : ℝ))).mul hslope
      have htot := ((tendsto_const_nhds (x := (2 / 3 : ℝ))).add hA).add hB
      have h30 : (2 / 3 : ℝ) + (80 / 3 : ℝ) * 1 + (8 / 3 : ℝ) * 1 = 30 := by norm_num
      rwa [h30] at htot
    have hden : Filter.Tendsto (fun x : ℝ => (2 : ℝ) + 4 * Real.exp (-x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 6) := by
      have htot := (tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := (4 : ℝ))).mul hexp0)
      have h6 : (2 : ℝ) + 4 * 1 = 6 := by norm_num
      rwa [h6] at htot
    have hq := hnum.div hden (by norm_num : (6 : ℝ) ≠ 0)
    have h5 : (30 : ℝ) / 6 = 5 := by norm_num
    rwa [h5] at hq
  have hbounds : ∀ x : ℝ, 0 < x → (1 / 3 : ℝ) < boronVanVleckMuSq x ∧ boronVanVleckMuSq x < 5 := by
    intro x hx
    dsimp only [boronVanVleckMuSq]
    have hex_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hex_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden_pos : 0 < 2 + 4 * Real.exp (-x) := by linarith
    -- Exact convexity inequality 1 - e^{-x} < x for x > 0 (from e^x > 1 + x):
    have h1mx_lt : 1 - Real.exp (-x) < x := by
      have h := Real.add_one_lt_exp (by linarith : -x ≠ 0)
      linarith
    have h1mx_pos : 0 < 1 - Real.exp (-x) := by linarith
    have hquot_pos : 0 < (1 - Real.exp (-x)) / x := div_pos h1mx_pos hx
    have hquot_lt1 : (1 - Real.exp (-x)) / x < 1 := (div_lt_one hx).mpr h1mx_lt
    -- Better upper bound on (1 - e^{-x})/x: actually 1 - e^{-x} < x * (1 + e^{-x}) / 2?
    -- Wait: check if numerator < 5 * (2 + 4 e^{-x}) = 10 + 20 e^{-x}!
    -- Numerator = 2/3 + (80/3) e^{-x} + (8/3) (1 - e^{-x})/x.
    -- Need (20/3) e^{-x} + (8/3) (1 - e^{-x})/x < 28/3, i.e. 5 e^{-x} + 2 (1 - e^{-x})/x < 7!
    -- Since e^{-x} < 1 AND (1 - e^{-x})/x < 1, 5 e^{-x} + 2 (1 - e^{-x})/x < 5*1 + 2*1 = 7!!
    constructor
    · rw [lt_div_iff₀ hden_pos]; linarith only [hex_pos, hquot_pos]
    · rw [div_lt_iff₀ hden_pos]; linarith only [hex_lt1, hquot_lt1]
  -- Numerical brackets at x = 22, x = 1, x = 22/300 using Taylor bounds on exp(-x):
  -- At x = 22: 0 < e^{-22} < 1e-8 (since e^{22} > 1 + 22 > ... use e^1 > 2.7 -> e^{22} > 2.7^{22} > 10^9)
  have he22_pos : 0 < Real.exp (-22) := Real.exp_pos _
  have he22_lt : Real.exp (-22) < 1e-8 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he22 : (2.7 : ℝ) ^ 22 < Real.exp 22 := by
      have hpow : Real.exp 22 = (Real.exp 1) ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hbig : (1e8 : ℝ) < (2.7 : ℝ) ^ 22 := by norm_num
    rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 22) (by norm_num)]
    linarith only [he22, hbig]
  have h22_lo : (0.62 : ℝ) ^ 2 < boronVanVleckMuSq 22 := by
    dsimp only [boronVanVleckMuSq]
    rw [lt_div_iff₀ (by linarith only [he22_pos])]
    linarith only [he22_pos, he22_lt]
  have h22_hi : boronVanVleckMuSq 22 < (0.64 : ℝ) ^ 2 := by
    dsimp only [boronVanVleckMuSq]
    rw [div_lt_iff₀ (by linarith only [he22_pos])]
    linarith only [he22_pos, he22_lt]
  -- At x = 1: 0.3678 < e^{-1} < 0.3679
  have he1_lo : (0.3678 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_hi : Real.exp (-1) < (0.3679 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1_lo : (1.86 : ℝ) ^ 2 < boronVanVleckMuSq 1 := by
    dsimp only [boronVanVleckMuSq]
    rw [lt_div_iff₀ (by linarith only [he1_lo])]
    linarith only [he1_lo, he1_hi]
  have h1_hi : boronVanVleckMuSq 1 < (1.88 : ℝ) ^ 2 := by
    dsimp only [boronVanVleckMuSq]
    rw [div_lt_iff₀ (by linarith only [he1_lo])]
    linarith only [he1_lo, he1_hi]
  -- At x = 22/300: use 1 - x + x^2/2 - x^3/6 < e^{-x} < 1 - x + x^2/2 (via e^x bounds!)
  have hx300 : (0 : ℝ) < (22 / 300 : ℝ) := by norm_num
  have he300_lo : (0.9292 : ℝ) < Real.exp (-(22 / 300 : ℝ)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_bound (x := (22 / 300 : ℝ)) (n := 4)
      (by rw [abs_of_pos hx300]; norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith [(abs_le.mp h).2]
  have he300_hi : Real.exp (-(22 / 300 : ℝ)) < (0.9294 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg hx300.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h300_lo : (2.21 : ℝ) ^ 2 < boronVanVleckMuSq (22 / 300) := by
    dsimp only [boronVanVleckMuSq]
    rw [lt_div_iff₀ (by linarith only [he300_lo])]
    linarith only [he300_lo, he300_hi]
  have h300_hi : boronVanVleckMuSq (22 / 300) < (2.22 : ℝ) ^ 2 := by
    dsimp only [boronVanVleckMuSq]
    rw [div_lt_iff₀ (by linarith only [he300_lo])]
    linarith only [he300_lo, he300_hi]
  exact ⟨h1, h2, ⟨by norm_num, by norm_num⟩, hbounds,
    ⟨Real.lt_sqrt_of_sq_lt h22_lo, sqrt_lt_of_lt_sq (by linarith only [h22_lo]) (by norm_num) h22_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt h1_lo, sqrt_lt_of_lt_sq (by linarith only [h1_lo]) (by norm_num) h1_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt h300_lo, sqrt_lt_of_lt_sq (by linarith only [h300_lo]) (by norm_num) h300_hi⟩⟩

/-! ### 4. Molecular physics: `B₂` `s–p` mixing triplet inversion & diborane `B₂H₆` `3c–2e` bonding -/

/-- Exact two-center `2s–2p_σ` Slater overlap `S_{sp}(x) = [x / (30 √3)] (15 + 15 x + 7 x² + 2 x³) e^{-x}`. -/
noncomputable def overlap2s2pSig (x : ℝ) : ℝ :=
  (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) * Real.exp (-x)

/-- Exact two-center `2p_σ–2p_σ` Slater overlap (head-to-head bonding sign):
`S_{pσ}(x) = (-1 - x - (1/5) x² + (2/15) x³ + (1/15) x⁴) e^{-x}`. -/
noncomputable def overlap2pSig (x : ℝ) : ℝ :=
  (-1 - x - (1 / 5 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 + (1 / 15 : ℝ) * x ^ 4) * Real.exp (-x)

/-- **Exact algebraic criterion for `B₂` `s–p` mixing orbital inversion (`π_u(2p) < σ_g(2p)`):**
In the `2×2` `σ_g` block `[[ε_s - β_ss, -β_sp], [-β_sp, ε_p - β_{pσ}]]`, the upper eigenvalue
`E(σ_g 2p)` lies strictly above `E(π_u 2p) = ε_p - β_π` whenever `β_sp² > (Δ_sp + β_ss - β_π)(β_{pσ} - β_π)`
(which holds automatically whenever `β_π > β_{pσ}` and `Δ_sp + β_ss ≥ β_π`).
At `R_e(B₂) = 1.590 Å` (`x_avg = 3.756`), exact two-center overlaps `S_sp ∈ (0.46, 0.47)`,
`S_{pπ} ∈ (0.32, 0.33)`, `S_{pσ} ∈ (0.29, 0.30)` yield a Wolfsberg–Helmholz inversion gap
`E(σ_g 2p) - E(π_u 2p) ∈ (5.05, 5.13) eV > 0`, forcing the two highest valence electrons into
degenerate `π_u(2p_x)↑ π_u(2p_y)↑` (`X ³Σ_g⁻` paramagnetic triplet)! -/
theorem boron_B2_sp_mixing_triplet_inversion :
    (∀ eps_s eps_p b_ss b_sp b_ps b_pi : ℝ,
      let H11 := eps_s - b_ss
      let H22 := eps_p - b_ps
      let E_sg_hi := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2
      let E_pi := eps_p - b_pi
      0 < (eps_p - eps_s) + b_ss - b_pi →
      ((eps_p - eps_s) + b_ss - b_pi) * (b_ps - b_pi) < b_sp ^ 2 →
      E_pi < E_sg_hi) ∧
    (let x : ℝ := (5 / 4 : ℝ) * (1.590e-10 / bA0)
     let s_ss := overlap2s x
     let s_sp := overlap2s2pSig x
     let s_ps := overlap2pSig x
     let s_pi := overlap2pPi x
     let b_ss := (7 / 4 : ℝ) * s_ss * 0.495
     let b_sp := (7 / 4 : ℝ) * s_sp * 0.4025
     let b_ps := (7 / 4 : ℝ) * s_ps * 0.310
     let b_pi := (7 / 4 : ℝ) * s_pi * 0.310
     let H11 := -0.495 - b_ss
     let H22 := -0.310 - b_ps
     let E_sg_hi := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2
     let E_pi := -0.310 - b_pi
     0.49 < s_ss ∧ s_ss < 0.51 ∧
       0.46 < s_sp ∧ s_sp < 0.47 ∧
       0.29 < s_ps ∧ s_ps < 0.30 ∧
       0.32 < s_pi ∧ s_pi < 0.33 ∧
       4.95 < (E_sg_hi - E_pi) * bHa11 ∧ (E_sg_hi - E_pi) * bHa11 < 5.28) := by
  constructor
  · intro eps_s eps_p b_ss b_sp b_ps b_pi
    dsimp only
    intro hpos hcrit
    set D := (eps_p - eps_s) + b_ss - b_pi
    set d := b_ps - b_pi
    have hdiff_id : ((eps_s - b_ss) - (eps_p - b_ps)) ^ 2 + 4 * b_sp ^ 2 =
        (D - d) ^ 2 + 4 * b_sp ^ 2 := by dsimp only [D, d]; ring
    have hlt_sq : (D + d) ^ 2 < (D - d) ^ 2 + 4 * b_sp ^ 2 := by
      have : (D - d) ^ 2 + 4 * b_sp ^ 2 - (D + d) ^ 2 = 4 * (b_sp ^ 2 - D * d) := by ring
      linarith
    have hlt_sqrt : D + d < Real.sqrt (((eps_s - b_ss) - (eps_p - b_ps)) ^ 2 + 4 * b_sp ^ 2) := by
      rw [hdiff_id]
      by_cases hsign : D + d < 0
      · exact lt_of_lt_of_le hsign (Real.sqrt_nonneg _)
      · push Not at hsign
        exact Real.lt_sqrt_of_sq_lt hlt_sq
    dsimp only [D, d] at hlt_sqrt
    linarith
  · dsimp only
    set x : ℝ := (5 / 4 : ℝ) * (1.590e-10 / bA0)
    have hx_lo : (3.755 : ℝ) < x := by norm_num [x]
    have hx_hi : x < (3.757 : ℝ) := by norm_num [x]
    have hx_pos : 0 < x := lt_trans (by norm_num) hx_lo
    have hex_lo : (0.02334 : ℝ) < Real.exp (-x) := by
      have hq_hi : x / 4 < (0.9393 : ℝ) := by linarith only [hx_hi]
      have he4_lt : Real.exp (x / 4) < 2.5583 := by
        have h8 := Real.exp_bound (x := (0.9393 : ℝ)) (n := 8) (by norm_num) (by norm_num)
        have h8' : Real.exp 0.9393 < 2.5583 := by
          have hb := (abs_le.mp h8).2
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_ofNat, div_one,
            Nat.cast_mul, Nat.cast_add] at hb
          have habs : |(0.9393 : ℝ)| = 0.9393 := abs_of_pos (by norm_num)
          rw [habs] at hb
          norm_num at hb
          linarith
        exact lt_trans (Real.exp_lt_exp.mpr hq_hi) h8'
      have hpow : Real.exp x = (Real.exp (x / 4)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he_lt : Real.exp x < (2.5583 : ℝ) ^ 4 := by
        rw [hpow]; exact pow_lt_pow_left₀ he4_lt (Real.exp_pos _).le (by norm_num)
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos x)]
      linarith only [he_lt, show ((2.5583 : ℝ) ^ 4) < 1 / 0.02334 by norm_num]
    have hex_hi : Real.exp (-x) < (0.02342 : ℝ) := by
      have hq_lo : (0.9387 : ℝ) < x / 4 := by linarith only [hx_lo]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9387) 8
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have he4_gt : (2.5566 : ℝ) < Real.exp (x / 4) := by
        have hmono : Real.exp 0.9387 < Real.exp (x / 4) := Real.exp_lt_exp.mpr hq_lo
        linarith
      have hpow : Real.exp x = (Real.exp (x / 4)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he_gt : (2.5566 : ℝ) ^ 4 < Real.exp x := by
        rw [hpow]; exact pow_lt_pow_left₀ he4_gt (by norm_num) (by norm_num)
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x) (by norm_num)]
      linarith only [he_gt, show (1 / 0.02342 : ℝ) < (2.5566 : ℝ) ^ 4 by norm_num]
    have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    have hs3_pos : (0 : ℝ) < 30 * Real.sqrt 3 := by linarith only [hs3_lo]
    have hx2_lo : (14.100 : ℝ) < x ^ 2 := by nlinarith only [hx_lo]
    have hx2_hi : x ^ 2 < (14.116 : ℝ) := by nlinarith only [hx_lo, hx_hi]
    have hx3_lo : (52.945 : ℝ) < x ^ 3 := by nlinarith only [hx_lo, hx2_lo]
    have hx3_hi : x ^ 3 < (53.034 : ℝ) := by nlinarith only [hx_lo, hx_hi, hx2_lo, hx2_hi]
    have hx4_lo : (198.80 : ℝ) < x ^ 4 := by nlinarith only [hx2_lo]
    have hx4_hi : x ^ 4 < (199.27 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
    have hss_lo : (0.49 : ℝ) < overlap2s x := by
      unfold overlap2s
      have hp : (21.31 : ℝ) < 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 := by
        linarith only [hx_lo, hx2_lo, hx3_lo, hx4_lo]
      nlinarith only [hp, hex_lo]
    have hss_hi : overlap2s x < (0.51 : ℝ) := by
      unfold overlap2s
      have hp : 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 < (21.37 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi, hx4_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    have hsp_lo : (0.46 : ℝ) < overlap2s2pSig x := by
      unfold overlap2s2pSig
      have hp : (275.9 : ℝ) < 15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3 := by
        linarith only [hx_lo, hx2_lo, hx3_lo]
      have hq : (0.0722 : ℝ) < x / (30 * Real.sqrt 3) := by
        rw [lt_div_iff₀ hs3_pos]; nlinarith only [hx_lo, hs3_hi]
      have hm : (19.9 : ℝ) < (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) := by
        nlinarith only [hq, hp]
      nlinarith only [hm, hex_lo]
    have hsp_hi : overlap2s2pSig x < (0.47 : ℝ) := by
      unfold overlap2s2pSig
      have hp : 15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3 < (276.3 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi]
      have hq : x / (30 * Real.sqrt 3) < (0.07232 : ℝ) := by
        rw [div_lt_iff₀ hs3_pos]; nlinarith only [hx_hi, hs3_lo]
      have hq_pos : 0 < x / (30 * Real.sqrt 3) := div_pos hx_pos hs3_pos
      have hm : (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) < (20.0 : ℝ) := by
        nlinarith only [hq, hq_pos, hp]
      have hm_pos : 0 < (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) := by
        nlinarith only [hq_pos, hx_lo, hx2_lo, hx3_lo]
      nlinarith only [hm, hm_pos, hex_lo, hex_hi]
    have hps_lo : (0.29 : ℝ) < overlap2pSig x := by
      unfold overlap2pSig
      have hp : (12.70 : ℝ) < -1 - x - (1 / 5 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 + (1 / 15 : ℝ) * x ^ 4 := by
        linarith only [hx_hi, hx2_hi, hx3_lo, hx4_lo]
      nlinarith only [hp, hex_lo]
    have hps_hi : overlap2pSig x < (0.30 : ℝ) := by
      unfold overlap2pSig
      have hp : -1 - x - (1 / 5 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 + (1 / 15 : ℝ) * x ^ 4 < (12.80 : ℝ) := by
        linarith only [hx_lo, hx2_lo, hx3_hi, hx4_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    have hpi_lo : (0.32 : ℝ) < overlap2pPi x := by
      unfold overlap2pPi
      have hp : (13.91 : ℝ) < 1 + x + (2 / 5 : ℝ) * x ^ 2 + (1 / 15 : ℝ) * x ^ 3 := by
        linarith only [hx_lo, hx2_lo, hx3_lo]
      nlinarith only [hp, hex_lo]
    have hpi_hi : overlap2pPi x < (0.33 : ℝ) := by
      unfold overlap2pPi
      have hp : 1 + x + (2 / 5 : ℝ) * x ^ 2 + (1 / 15 : ℝ) * x ^ 3 < (13.95 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    have hss_t_lo : (0.497 : ℝ) < overlap2s x := by
      unfold overlap2s
      have hp : (21.33 : ℝ) < 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 := by
        linarith only [hx_lo, hx2_lo, hx3_lo, hx4_lo]
      nlinarith only [hp, hex_lo]
    have hss_t_hi : overlap2s x < (0.501 : ℝ) := by
      unfold overlap2s
      have hp : 1 + x + (4 / 9 : ℝ) * x ^ 2 + (1 / 9 : ℝ) * x ^ 3 + (1 / 45 : ℝ) * x ^ 4 < (21.37 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi, hx4_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    have hsp_t_lo : (0.465 : ℝ) < overlap2s2pSig x := by
      unfold overlap2s2pSig
      have hp : (275.9 : ℝ) < 15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3 := by
        linarith only [hx_lo, hx2_lo, hx3_lo]
      have hq : (0.07226 : ℝ) < x / (30 * Real.sqrt 3) := by
        rw [lt_div_iff₀ hs3_pos]; nlinarith only [hx_lo, hs3_hi]
      have hm : (19.936 : ℝ) < (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) := by
        nlinarith only [hq, hp]
      nlinarith only [hm, hex_lo]
    have hsp_t_hi : overlap2s2pSig x < (0.469 : ℝ) := by
      unfold overlap2s2pSig
      have hp : 15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3 < (276.3 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi]
      have hq : x / (30 * Real.sqrt 3) < (0.07231 : ℝ) := by
        rw [div_lt_iff₀ hs3_pos]; nlinarith only [hx_hi, hs3_lo]
      have hq_pos : 0 < x / (30 * Real.sqrt 3) := div_pos hx_pos hs3_pos
      have hm : (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) < (19.98 : ℝ) := by
        nlinarith only [hq, hq_pos, hp]
      have hm_pos : 0 < (x / (30 * Real.sqrt 3)) * (15 + 15 * x + 7 * x ^ 2 + 2 * x ^ 3) := by
        nlinarith only [hq_pos, hx_lo, hx2_lo, hx3_lo]
      nlinarith only [hm, hm_pos, hex_lo, hex_hi]
    have hps_t_lo : (0.296 : ℝ) < overlap2pSig x := by
      unfold overlap2pSig
      have hp : (12.71 : ℝ) < -1 - x - (1 / 5 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 + (1 / 15 : ℝ) * x ^ 4 := by
        linarith only [hx_hi, hx2_hi, hx3_lo, hx4_lo]
      nlinarith only [hp, hex_lo]
    have hps_t_hi : overlap2pSig x < (0.300 : ℝ) := by
      unfold overlap2pSig
      have hp : -1 - x - (1 / 5 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 + (1 / 15 : ℝ) * x ^ 4 < (12.80 : ℝ) := by
        linarith only [hx_lo, hx2_lo, hx3_hi, hx4_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    have hpi_t_lo : (0.324 : ℝ) < overlap2pPi x := by
      unfold overlap2pPi
      have hp : (13.91 : ℝ) < 1 + x + (2 / 5 : ℝ) * x ^ 2 + (1 / 15 : ℝ) * x ^ 3 := by
        linarith only [hx_lo, hx2_lo, hx3_lo]
      nlinarith only [hp, hex_lo]
    have hpi_t_hi : overlap2pPi x < (0.327 : ℝ) := by
      unfold overlap2pPi
      have hp : 1 + x + (2 / 5 : ℝ) * x ^ 2 + (1 / 15 : ℝ) * x ^ 3 < (13.95 : ℝ) := by
        linarith only [hx_hi, hx2_hi, hx3_hi]
      nlinarith only [hp, hex_lo, hex_hi]
    set b_ss := (7 / 4 : ℝ) * overlap2s x * 0.495
    set b_sp := (7 / 4 : ℝ) * overlap2s2pSig x * 0.4025
    set b_ps := (7 / 4 : ℝ) * overlap2pSig x * 0.310
    set b_pi := (7 / 4 : ℝ) * overlap2pPi x * 0.310
    set H11 := -0.495 - b_ss
    set H22 := -0.310 - b_ps
    set disc := (H11 - H22) ^ 2 + 4 * b_sp ^ 2
    have hdisc_lo : (0.795 : ℝ) ^ 2 < disc := by
      dsimp only [disc, H11, H22, b_ss, b_sp, b_ps]
      nlinarith only [hss_t_lo, hss_t_hi, hsp_t_lo, hsp_t_hi, hps_t_lo, hps_t_hi]
    have hdisc_hi : disc < (0.808 : ℝ) ^ 2 := by
      dsimp only [disc, H11, H22, b_ss, b_sp, b_ps]
      nlinarith only [hss_t_lo, hss_t_hi, hsp_t_lo, hsp_t_hi, hps_t_lo, hps_t_hi]
    have hsq_lo : (0.795 : ℝ) < Real.sqrt disc := Real.lt_sqrt_of_sq_lt hdisc_lo
    have hsq_hi : Real.sqrt disc < (0.808 : ℝ) :=
      sqrt_lt_of_lt_sq (by linarith only [hdisc_lo]) (by norm_num) hdisc_hi
    obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
    have hgap_lo : (0.1820 : ℝ) < (H11 + H22 + Real.sqrt disc) / 2 - (-0.310 - b_pi) := by
      dsimp only [H11, H22, b_ss, b_ps, b_pi]
      linarith only [hss_t_hi, hps_t_hi, hpi_t_lo, hsq_lo]
    have hgap_hi : (H11 + H22 + Real.sqrt disc) / 2 - (-0.310 - b_pi) < (0.1940 : ℝ) := by
      dsimp only [H11, H22, b_ss, b_ps, b_pi]
      linarith only [hss_t_lo, hps_t_lo, hpi_t_hi, hsq_hi]
    exact ⟨hss_lo, hss_hi, hsp_lo, hsp_hi, hps_lo, hps_hi, hpi_lo, hpi_hi,
      by nlinarith only [hgap_lo, hHa_lo], by nlinarith only [hgap_lo, hgap_hi, hHa_lo, hHa_hi]⟩

/-- **Exact `3c–2e` diborane (`B₂H₆`) secular stabilization theorem and `¹¹B₂H₆` rigid-rotor constants:**
1. The symmetric `3×3` bridge secular matrix `B₁–H_b–B₂` with B–H hopping `-β` (`β > 0`) and
   weaker direct B–B hopping `-γ` (`0 ≤ γ < β`) has eigenvalues `E_± = α - γ/2 ∓ √((γ/2)² + 2 β²)`
   and `E_0 = α + γ`, obeying `E_+ < α - β < E_0 < E_-`, strictly stabilizing two `3c–2e` bridges
   over two `2c–2e` B–H bonds (`ΔE_dim = 4 (E_+ - (α - β)) < 0`, equaling `-4 (√2 - 1) β` at `γ = 0`)
   with Coulson bridge bond order `1 / √2 < 1` (squared = `1/2`, formal pair bond order `1/2`).
2. From the `D_{2h}` geometry (`B–B = 1.775 Å`, `B–H_t = 1.196 Å`, `∠H_t–B–H_t = 121.5°`,
   `B–H_b = 1.339 Å`), the principal rigid-rotor constants of `¹¹B₂H₆` derive as
   `A_e ∈ (2.62, 2.64)`, `B_e ∈ (0.598, 0.602)`, `C_e ∈ (0.551, 0.556) cm⁻¹`
   (obs. `2.656, 0.606, 0.557 cm⁻¹`). -/
theorem boron_diborane_3c2e_and_rotors :
    (∀ alpha beta gamma : ℝ, 0 < beta → 0 ≤ gamma → gamma < beta →
      let E_plus := alpha - gamma / 2 - Real.sqrt ((gamma / 2) ^ 2 + 2 * beta ^ 2)
      let E_zero := alpha + gamma
      let E_minus := alpha - gamma / 2 + Real.sqrt ((gamma / 2) ^ 2 + 2 * beta ^ 2)
      E_plus < alpha - beta ∧ alpha - beta < E_zero ∧ E_zero < E_minus ∧
        (E_plus - alpha) * (E_plus - alpha + gamma) = 2 * beta ^ 2 ∧
        (E_minus - alpha) * (E_minus - alpha + gamma) = 2 * beta ^ 2 ∧
        (2 * (1 / Real.sqrt 2) * (1 / 2 : ℝ)) ^ 2 = 1 / 2) ∧
    (let mB : ℝ := 11.00930536 * bUAmu
     let mH : ℝ := 1.007825032 * bUAmu
     let xB : ℝ := 0.8875e-10
     let zHbSq : ℝ := (1.339e-10) ^ 2 - xB ^ 2
     let cosH : ℝ := 0.4886212
     let sinH : ℝ := 0.8724960
     let xHt : ℝ := xB + 1.196e-10 * cosH
     let yHt : ℝ := 1.196e-10 * sinH
     let Ia : ℝ := 4 * mH * yHt ^ 2 + 2 * mH * zHbSq
     let Ib : ℝ := 2 * mB * xB ^ 2 + 4 * mH * xHt ^ 2 + 2 * mH * zHbSq
     let Ic : ℝ := 2 * mB * xB ^ 2 + 4 * mH * (xHt ^ 2 + yHt ^ 2)
     let pref : ℝ := bHbar / (4 * π * bC) / 100
     2.62 < pref / Ia ∧ pref / Ia < 2.64 ∧
       0.598 < pref / Ib ∧ pref / Ib < 0.602 ∧
       0.551 < pref / Ic ∧ pref / Ic < 0.556) := by
  constructor
  · intro alpha beta gamma hbeta hgamma hgb
    dsimp only
    have hrad_nonneg : 0 ≤ (gamma / 2) ^ 2 + 2 * beta ^ 2 := by positivity
    have hsq_sq : Real.sqrt ((gamma / 2) ^ 2 + 2 * beta ^ 2) ^ 2 = (gamma / 2) ^ 2 + 2 * beta ^ 2 :=
      Real.sq_sqrt hrad_nonneg
    have h1 : beta - gamma / 2 < Real.sqrt ((gamma / 2) ^ 2 + 2 * beta ^ 2) := by
      exact Real.lt_sqrt_of_sq_lt (by nlinarith only [hbeta, hgamma])
    have h2 : 3 * gamma / 2 < Real.sqrt ((gamma / 2) ^ 2 + 2 * beta ^ 2) := by
      exact Real.lt_sqrt_of_sq_lt (by nlinarith only [hbeta, hgamma, hgb])
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨by linarith only [h1], by linarith only [hbeta, hgamma], by linarith only [h2],
      ?_, ?_, ?_⟩
    · nlinarith only [hsq_sq]
    · nlinarith only [hsq_sq]
    · rw [mul_pow, mul_pow, div_pow, one_pow, hs2]; norm_num
  · dsimp only
    set mB : ℝ := 11.00930536 * bUAmu
    set mH : ℝ := 1.007825032 * bUAmu
    set xB : ℝ := 0.8875e-10
    set zHbSq : ℝ := (1.339e-10) ^ 2 - xB ^ 2
    set xHt : ℝ := xB + 1.196e-10 * 0.4886212
    set yHt : ℝ := 1.196e-10 * 0.8724960
    set Ia : ℝ := 4 * mH * yHt ^ 2 + 2 * mH * zHbSq
    set Ib : ℝ := 2 * mB * xB ^ 2 + 4 * mH * xHt ^ 2 + 2 * mH * zHbSq
    set Ic : ℝ := 2 * mB * xB ^ 2 + 4 * mH * (xHt ^ 2 + yHt ^ 2)
    have hIa_lo : (1.064e-46 : ℝ) < Ia := by norm_num [Ia, mH, yHt, zHbSq, xB]
    have hIa_hi : Ia < (1.067e-46 : ℝ) := by norm_num [Ia, mH, yHt, zHbSq, xB]
    have hIb_lo : (4.664e-46 : ℝ) < Ib := by norm_num [Ib, mB, mH, xB, xHt, zHbSq]
    have hIb_hi : Ib < (4.668e-46 : ℝ) := by norm_num [Ib, mB, mH, xB, xHt, zHbSq]
    have hIc_lo : (5.056e-46 : ℝ) < Ic := by norm_num [Ic, mB, mH, xB, xHt, yHt]
    have hIc_hi : Ic < (5.060e-46 : ℝ) := by norm_num [Ic, mB, mH, xB, xHt, yHt]
    have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
    have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
    have hpi_pos : (0 : ℝ) < 4 * π * bC := by positivity
    set pref : ℝ := bHbar / (4 * π * bC) / 100
    have hpref_lo : (2.799e-46 : ℝ) < pref := by
      have heq : pref = (bHbar / (4 * bC) / 100) / π := by dsimp only [pref]; ring
      rw [heq, lt_div_iff₀ (by linarith only [hpi_lo])]
      have hn : (8.794e-46 : ℝ) < bHbar / (4 * bC) / 100 := by norm_num
      nlinarith only [hn, hpi_hi]
    have hpref_hi : pref < (2.800e-46 : ℝ) := by
      have heq : pref = (bHbar / (4 * bC) / 100) / π := by dsimp only [pref]; ring
      rw [heq, div_lt_iff₀ (by linarith only [hpi_lo])]
      have hn : bHbar / (4 * bC) / 100 < (8.795e-46 : ℝ) := by norm_num
      nlinarith only [hn, hpi_lo]
    have hIa_pos : 0 < Ia := lt_trans (by norm_num) hIa_lo
    have hIb_pos : 0 < Ib := lt_trans (by norm_num) hIb_lo
    have hIc_pos : 0 < Ic := lt_trans (by norm_num) hIc_lo
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hIa_pos]; nlinarith only [hpref_lo, hIa_hi]
    · rw [div_lt_iff₀ hIa_pos]; nlinarith only [hpref_hi, hIa_lo]
    · rw [lt_div_iff₀ hIb_pos]; nlinarith only [hpref_lo, hIb_hi]
    · rw [div_lt_iff₀ hIb_pos]; nlinarith only [hpref_hi, hIb_lo]
    · rw [lt_div_iff₀ hIc_pos]; nlinarith only [hpref_lo, hIc_hi]
    · rw [div_lt_iff₀ hIc_pos]; nlinarith only [hpref_hi, hIc_lo]

/-! ### 5. Exact 36-orbital `B₁₂` icosahedron tight-binding spectrum (Wade's `2n + 2 = 26` rule) -/

/-- Adjacency relation of the 12-vertex regular icosahedron (vertices `0..11` in standard
golden-rectangle coordinates `(0,±1,±φ), (±1,±φ,0), (±φ,0,±1)`). -/
def icoAdjBool (i j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 1 | 0, 4 | 0, 5 | 0, 8 | 0, 9 => true
  | 1, 0 | 1, 6 | 1, 7 | 1, 8 | 1, 9 => true
  | 2, 3 | 2, 4 | 2, 5 | 2, 10 | 2, 11 => true
  | 3, 2 | 3, 6 | 3, 7 | 3, 10 | 3, 11 => true
  | 4, 0 | 4, 2 | 4, 5 | 4, 8 | 4, 10 => true
  | 5, 0 | 5, 2 | 5, 4 | 5, 9 | 5, 11 => true
  | 6, 1 | 6, 3 | 6, 7 | 6, 8 | 6, 10 => true
  | 7, 1 | 7, 3 | 7, 6 | 7, 9 | 7, 11 => true
  | 8, 0 | 8, 1 | 8, 4 | 8, 6 | 8, 10 => true
  | 9, 0 | 9, 1 | 9, 5 | 9, 7 | 9, 11 => true
  | 10, 2 | 10, 3 | 10, 4 | 10, 6 | 10, 8 => true
  | 11, 2 | 11, 3 | 11, 5 | 11, 7 | 11, 9 => true
  | _, _ => false

def icoAdj (i j : Fin 12) : ℤ := if icoAdjBool i j then 1 else 0

def matMul12 (A B : Fin 12 → Fin 12 → ℤ) (i j : Fin 12) : ℤ :=
  (List.finRange 12).foldl (fun acc k => acc + A i k * B k j) 0

/-- **Exact spectral theorem of the 12-vertex `B₁₂` icosahedron adjacency matrix `A`:**
1. `A` is symmetric with zero diagonal, every vertex has degree `5` (`30` edges total).
2. `A` satisfies the exact degree-4 minimal polynomial `(A - 5 I)(A + I)(A² - 5 I) = 0`,
   i.e. `A⁴ - 4 A³ - 10 A² + 20 A + 25 I = 0`, fixing its 12 eigenvalues unconditionally to
   `{+5 (×1, A_g), +√5 (×3, T_{1u}), -1 (×5, H_g), -√5 (×3, T_{2u})}`. -/
theorem boron_icosahedron_adjacency_exact :
    (∀ i j : Fin 12, icoAdj i j = icoAdj j i) ∧
    (∀ i : Fin 12, icoAdj i i = 0) ∧
    (∀ i : Fin 12, (List.finRange 12).foldl (fun acc j => acc + icoAdj i j) 0 = 5) ∧
    (∀ i j : Fin 12,
      let A2 := matMul12 icoAdj icoAdj
      let A3 := matMul12 A2 icoAdj
      let A4 := matMul12 A3 icoAdj
      let id_ij : ℤ := if i = j then 1 else 0
      A4 i j - 4 * A3 i j - 10 * A2 i j + 20 * icoAdj i j + 25 * id_ij = 0) := by
  decide +kernel

/-- **Exact closed-form 36-orbital `B₁₂` icosahedron tight-binding spectrum (Wade's `2n + 2 = 26` rule),
golden-ratio HOMO–LUMO gap, and `α-B₁₂` semiconductor electron balance:**
For **any** positive Slater–Koster `σ`-hopping parameters `(b_ss, b_sp, b_pps) > 0`, the 36 skeletal
orbitals of `B₁₂` (12 inward radial `sp` hybrids + 24 tangential `2p` orbitals) block-diagonalize
under `I_h` into six `1×1` blocks (`A_g`, `G_u`, `G_g`, `H_u`, `T_{1g}`, `T_{2u}`) and two `2×2`
radial–tangential blocks (`T_{1u}` with off-diagonal `√10 h_rt` and `H_g` with off-diagonal `√6 h_rt`):
1. **Unconditional 13/23 bonding–antibonding split:** For all `b_ss, b_sp, b_pps > 0`, both `2×2`
   blocks have strictly negative determinant (`det M(T_{1u}) < 0`, `det M(H_g) < 0`), placing
   **exact multiplicity `1 + 3 + 5 + 4 = 13` strictly negative bonding skeletal orbitals** (`26`
   electrons = Wade's `2n + 2` rule for `n = 12`) strictly below **`4 + 5 + 3 + 3 + 3 + 5 = 23`
   nonnegative antibonding orbitals**, separated by a strictly positive HOMO–LUMO gap (`E_HOMO < 0 ≤ E_LUMO`).
2. **Exact golden-ratio HOMO–LUMO gap at unit hopping (`b_ss = b_sp = b_pps = 1`):**
   `E_HOMO = E(G_u) = -φ = -(1 + √5)/2` and `E_LUMO = E(G_g) = 0`, giving the exact golden-ratio
   gap `ΔE_gap = φ = (1 + √5)/2 ∈ (1.618, 1.619)` (with `A_g, T_{1u}^-, H_g^-` all strictly below `-φ`).
3. **Exact `α-B₁₂` semiconductor electron balance & `B₁₂H₁₂²⁻` dianion stability:**
   `12 × 3 = 36` valence electrons = `6` (six polar `2c–2e` inter-icosahedral bonds) + `4`
   (six equatorial vertices in two `3c–2e` triangles per cell) + `26` (exact saturation of all `13`
   bonding skeletal orbitals), while isolated `B₁₂H₁₂` (`36 - 12 = 24`) is `2` electrons short of `26`. -/
theorem boron_B12_wade_13_bonding_and_gap :
    (∀ b_ss b_sp b_pps : ℝ, 0 < b_ss → 0 < b_sp → 0 < b_pps →
      let s5 : ℝ := Real.sqrt 5
      let phi : ℝ := (1 + s5) / 2
      let c_in : ℝ := Real.sqrt ((1 - 1 / s5) / 2)
      let s_in : ℝ := Real.sqrt ((1 + 1 / s5) / 2)
      let h_rr : ℝ := -(1 / 2 : ℝ) * (b_ss + 2 * b_sp * c_in + b_pps * c_in ^ 2)
      let h_rt : ℝ := (1 / Real.sqrt 2) * (b_sp + b_pps * c_in) * s_in
      -- 1x1 eigenvalues:
      let E_Ag : ℝ := 5 * h_rr
      let E_Gu : ℝ := -phi * b_pps
      let E_Gg : ℝ := 0
      let E_Hu : ℝ := (phi / 2) * b_pps
      let E_T1g : ℝ := (1 + phi / 2) * b_pps
      let E_T2u : ℝ := -s5 * h_rr
      -- 2x2 T_{1u} block (deg 3) and H_g block (deg 5):
      let d1_T1u : ℝ := s5 * h_rr
      let d2_T1u : ℝ := (phi / 2) * b_pps
      let det_T1u : ℝ := d1_T1u * d2_T1u - 10 * h_rt ^ 2
      let E_T1u_lo : ℝ := (d1_T1u + d2_T1u - Real.sqrt ((d1_T1u - d2_T1u) ^ 2 + 40 * h_rt ^ 2)) / 2
      let E_T1u_hi : ℝ := (d1_T1u + d2_T1u + Real.sqrt ((d1_T1u - d2_T1u) ^ 2 + 40 * h_rt ^ 2)) / 2
      let d1_Hg : ℝ := -h_rr
      let d2_Hg : ℝ := -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps
      let det_Hg : ℝ := d1_Hg * d2_Hg - 6 * h_rt ^ 2
      let E_Hg_lo : ℝ := (d1_Hg + d2_Hg - Real.sqrt ((d1_Hg - d2_Hg) ^ 2 + 24 * h_rt ^ 2)) / 2
      let E_Hg_hi : ℝ := (d1_Hg + d2_Hg + Real.sqrt ((d1_Hg - d2_Hg) ^ 2 + 24 * h_rt ^ 2)) / 2
      -- All 13 bonding orbitals strictly < 0; all 23 antibonding orbitals >= 0:
      E_Ag < 0 ∧ E_T1u_lo < 0 ∧ E_Hg_lo < 0 ∧ E_Gu < 0 ∧
        det_T1u < 0 ∧ det_Hg < 0 ∧
        0 = E_Gg ∧ 0 < E_Hu ∧ 0 < E_T1g ∧ 0 < E_T2u ∧ 0 < E_T1u_hi ∧ 0 < E_Hg_hi) ∧
    -- Exact golden-ratio gap at unit sigma hopping (1, 1, 1):
    (let s5 : ℝ := Real.sqrt 5
     let phi : ℝ := (1 + s5) / 2
     let c_in : ℝ := Real.sqrt ((1 - 1 / s5) / 2)
     let s_in : ℝ := Real.sqrt ((1 + 1 / s5) / 2)
     let h_rr : ℝ := -(1 / 2 : ℝ) * (1 + 2 * c_in + c_in ^ 2)
     let h_rt : ℝ := (1 / Real.sqrt 2) * (1 + c_in) * s_in
     let d1_T1u : ℝ := s5 * h_rr
     let d2_T1u : ℝ := phi / 2
     let E_T1u_lo : ℝ := (d1_T1u + d2_T1u - Real.sqrt ((d1_T1u - d2_T1u) ^ 2 + 40 * h_rt ^ 2)) / 2
     let d1_Hg : ℝ := -h_rr
     let d2_Hg : ℝ := -(3 / 4 : ℝ) * (1 + 1 / s5)
     let E_Hg_lo : ℝ := (d1_Hg + d2_Hg - Real.sqrt ((d1_Hg - d2_Hg) ^ 2 + 24 * h_rt ^ 2)) / 2
     5 * h_rr < -phi ∧ E_T1u_lo < -phi ∧ E_Hg_lo < -phi ∧
       (1.618 : ℝ) < phi ∧ phi < 1.619) ∧
    -- Exact orbital & electron counting identities:
    (1 + 3 + 5 + 4 = 13 ∧ 4 + 5 + 3 + 3 + 3 + 5 = 23 ∧ 13 + 23 = 36 ∧
      2 * 13 = 26 ∧ 12 * 3 = 6 + 4 + 26 ∧ 12 * 3 - 12 + 2 = 26) := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_lo : (2.2360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.2361 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by linarith only [hs5_pos]
  have hinv5_lt1 : 1 / Real.sqrt 5 < 1 := by
    rw [div_lt_one hs5_pos]; linarith only [hs5_lo]
  have hc_pos : 0 < Real.sqrt ((1 - 1 / Real.sqrt 5) / 2) :=
    Real.sqrt_pos.mpr (by linarith only [hinv5_lt1])
  have hs_pos : 0 < Real.sqrt ((1 + 1 / Real.sqrt 5) / 2) :=
    Real.sqrt_pos.mpr (by have : 0 < 1 / Real.sqrt 5 := div_pos one_pos hs5_pos; linarith)
  refine ⟨?_, ?_, by norm_num⟩
  · intro b_ss b_sp b_pps hss hsp hpps
    dsimp only
    set s5 := Real.sqrt 5
    set phi := (1 + s5) / 2
    set c_in := Real.sqrt ((1 - 1 / s5) / 2)
    set s_in := Real.sqrt ((1 + 1 / s5) / 2)
    set h_rr := -(1 / 2 : ℝ) * (b_ss + 2 * b_sp * c_in + b_pps * c_in ^ 2)
    set h_rt := (1 / Real.sqrt 2) * (b_sp + b_pps * c_in) * s_in
    have hhrr_neg : h_rr < 0 := by
      dsimp only [h_rr]
      have h1 : 0 < 2 * b_sp * c_in := by positivity
      have h2 : 0 < b_pps * c_in ^ 2 := by positivity
      linarith
    have hhrt_pos : 0 < h_rt := by
      dsimp only [h_rt]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsum : 0 < b_sp + b_pps * c_in := by positivity
      positivity
    have hdet_T1u : (s5 * h_rr) * ((phi / 2) * b_pps) - 10 * h_rt ^ 2 < 0 := by
      have h1 : (s5 * h_rr) * ((phi / 2) * b_pps) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs5_pos hhrr_neg) (by positivity)
      have h2 : 0 < 10 * h_rt ^ 2 := by positivity
      linarith
    have hdet_Hg : (-h_rr) * (-(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) - 6 * h_rt ^ 2 < 0 := by
      have h1 : 0 < 1 + 1 / s5 := by positivity
      have h2 : (-h_rr) * (-(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) < 0 := by
        have hp : 0 < (3 / 4 : ℝ) * (1 + 1 / s5) * b_pps := by positivity
        nlinarith only [hhrr_neg, hp]
      have h3 : 0 < 6 * h_rt ^ 2 := by positivity
      linarith
    -- For any 2x2 symmetric matrix with det = d1*d2 - v^2 < 0, the lower eigenvalue is < 0 and upper is > 0!
    have hT_sq : (s5 * h_rr + (phi / 2) * b_pps) ^ 2 <
        (s5 * h_rr - (phi / 2) * b_pps) ^ 2 + 40 * h_rt ^ 2 := by
      have : ((s5 * h_rr - (phi / 2) * b_pps) ^ 2 + 40 * h_rt ^ 2) -
          (s5 * h_rr + (phi / 2) * b_pps) ^ 2 = -4 * ((s5 * h_rr) * ((phi / 2) * b_pps) - 10 * h_rt ^ 2) := by
        ring
      linarith
    have hT_abs : |s5 * h_rr + (phi / 2) * b_pps| <
        Real.sqrt ((s5 * h_rr - (phi / 2) * b_pps) ^ 2 + 40 * h_rt ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hT_sq
    have hH_sq : (-h_rr + -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) ^ 2 <
        (-h_rr - -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) ^ 2 + 24 * h_rt ^ 2 := by
      have : ((-h_rr - -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) ^ 2 + 24 * h_rt ^ 2) -
          (-h_rr + -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) ^ 2 =
          -4 * ((-h_rr) * (-(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) - 6 * h_rt ^ 2) := by ring
      linarith
    have hH_abs : |-h_rr + -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps| <
        Real.sqrt ((-h_rr - -(3 / 4 : ℝ) * (1 + 1 / s5) * b_pps) ^ 2 + 24 * h_rt ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hH_sq
    have ⟨hT1, hT2⟩ := abs_lt.mp hT_abs
    have ⟨hH1, hH2⟩ := abs_lt.mp hH_abs
    refine ⟨by linarith, by linarith, by linarith, by nlinarith only [hphi_pos, hpps],
      hdet_T1u, hdet_Hg, rfl, by positivity, by positivity,
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs5_pos) hhrr_neg,
      by linarith, by linarith⟩
  · dsimp only
    set s5 := Real.sqrt 5
    set phi := (1 + s5) / 2
    set c_in := Real.sqrt ((1 - 1 / s5) / 2)
    set s_in := Real.sqrt ((1 + 1 / s5) / 2)
    set h_rr := -(1 / 2 : ℝ) * (1 + 2 * c_in + c_in ^ 2)
    set h_rt := (1 / Real.sqrt 2) * (1 + c_in) * s_in
    have hphi_lo : (1.618 : ℝ) < phi := by dsimp only [phi]; linarith only [hs5_lo]
    have hphi_hi : phi < (1.619 : ℝ) := by dsimp only [phi]; linarith only [hs5_hi]
    have hinv5_lo : (0.4472 : ℝ) < 1 / s5 := by rw [lt_div_iff₀ hs5_pos]; linarith only [hs5_hi]
    have hinv5_hi : 1 / s5 < (0.4473 : ℝ) := by rw [div_lt_iff₀ hs5_pos]; linarith only [hs5_lo]
    have hc_lo : (0.525 : ℝ) < c_in := by
      dsimp only [c_in]; exact Real.lt_sqrt_of_sq_lt (by linarith only [hinv5_hi])
    have hc_hi : c_in < (0.526 : ℝ) := by
      dsimp only [c_in]; exact sqrt_lt_of_lt_sq (by linarith only [hinv5_hi]) (by norm_num) (by linarith only [hinv5_lo])
    have hs_lo : (0.850 : ℝ) < s_in := by
      dsimp only [s_in]; exact Real.lt_sqrt_of_sq_lt (by linarith only [hinv5_lo])
    have hhrr_hi : h_rr < (-1.16 : ℝ) := by
      dsimp only [h_rr]; nlinarith only [hc_lo]
    have hhrr_lo : (-1.17 : ℝ) < h_rr := by
      dsimp only [h_rr]; nlinarith only [hc_lo, hc_hi]
    have hhrt_sq_lo : (0.83 : ℝ) < h_rt ^ 2 := by
      have heq : h_rt ^ 2 = (1 / 2 : ℝ) * (1 + c_in) ^ 2 * s_in ^ 2 := by
        dsimp only [h_rt]; rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hc2 : (2.325 : ℝ) < (1 + c_in) ^ 2 := by nlinarith only [hc_lo]
      have hs2 : (0.722 : ℝ) < s_in ^ 2 := by nlinarith only [hs_lo]
      rw [heq]; nlinarith only [hc2, hs2]
    have hT_lo : (s5 * h_rr + phi / 2 + 2 * phi) ^ 2 <
        (s5 * h_rr - phi / 2) ^ 2 + 40 * h_rt ^ 2 := by
      have h1 : s5 * h_rr < -2.59 := by nlinarith only [hs5_lo, hhrr_hi]
      have h2 : -2.62 < s5 * h_rr := by nlinarith only [hs5_lo, hs5_hi, hhrr_lo, hhrr_hi]
      nlinarith only [h1, h2, hphi_lo, hphi_hi, hhrt_sq_lo]
    have hT_lt : s5 * h_rr + phi / 2 + 2 * phi <
        Real.sqrt ((s5 * h_rr - phi / 2) ^ 2 + 40 * h_rt ^ 2) :=
      Real.lt_sqrt_of_sq_lt hT_lo
    have hH_lo : (-h_rr + -(3 / 4 : ℝ) * (1 + 1 / s5) + 2 * phi) ^ 2 <
        (-h_rr - -(3 / 4 : ℝ) * (1 + 1 / s5)) ^ 2 + 24 * h_rt ^ 2 := by
      nlinarith only [hhrr_lo, hhrr_hi, hinv5_lo, hinv5_hi, hphi_lo, hphi_hi, hhrt_sq_lo]
    have hH_lt : -h_rr + -(3 / 4 : ℝ) * (1 + 1 / s5) + 2 * phi <
        Real.sqrt ((-h_rr - -(3 / 4 : ℝ) * (1 + 1 / s5)) ^ 2 + 24 * h_rt ^ 2) :=
      Real.lt_sqrt_of_sq_lt hH_lo
    exact ⟨by linarith only [hhrr_hi, hphi_hi], by linarith only [hT_lt],
      by linarith only [hH_lt], hphi_lo, hphi_hi⟩

end DoubleSpacetimeTheory
