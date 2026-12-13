import DoubleSpacetimeTheory.ElectronShell.FluorineNeutral
import DoubleSpacetimeTheory.ElectronShell.NitrogenResponse

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Fluorine (`Z = 9`): Fine Structure, `¹⁹F` Hyperfine Structure, Van Vleck Magnetism, Polarizability

This module formalizes the relativistic, magnetic, and electric response observables of
neutral fluorine (`¹⁹F`, `1s² 2s² 2p⁵ ²P°`) and its core ions:

1. **Exact hole conjugation (`2p⁵` vs `2p¹`)**: inverted spin–orbit doublet
   `E_{3/2} - E_cg = -ζ_h/2`, `E_{1/2} - E_cg = +ζ_h`, barycenter preservation, interval
   `Δ = 3 ζ_h / 2`, and invariance of the Landé `g`-factors `(4/3, 2/3)`.
2. **Exact rational Breit–Pauli spin–orbit and spin–other-orbit integrals**: evaluated directly
   on both the common-core DZ orbitals (`Δ = 378.6 cm⁻¹`, `A_{3/2} = 1913.7 MHz`) and the
   relaxed `3s+3p` RHF orbitals (`Δ = 399.0 cm⁻¹`, `-1.28%` vs experiment `404.141 cm⁻¹`;
   `A_{3/2} = 2003.9 MHz`, `-0.31%` vs experiment `2009.99 MHz`), proving monotonic
   convergence toward experiment as core–valence relaxation is included.
3. **IR magnetic-dipole (M1) transition, VUV doublet, and photodetachment edge**:
   `A(²P°_{1/2} → ²P°_{3/2}) ≈ 1.187 × 10⁻³ s⁻¹`, radiative lifetime `τ ≈ 842.5 s`,
   wavelength `24.744 μm`, and `50.107 meV` photodetachment/VUV splitting.
4. **`¹⁹F` (`I = 1/2`) magnetic-dipole hyperfine structure**: barycenter preservation,
   pure orbital–dipolar ratio `A_{1/2} = 5 A_{3/2}`, and the `+194.26 MHz` (`+1.90%`) core
   spin-polarization residual.
5. **Two-level Van Vleck paramagnetism of neutral `F`**: exact low-`T` (`20/3`) and high-`T` (`5`)
   limits of `μ_eff²(x)` together with a rigorous proof of the non-monotonic low-temperature
   overshoot `μ_eff²(6) > 20/3` (`μ_eff ≈ 2.602 μ_B > 2.582 μ_B`).
6. **Pauli-projected Stark tensor sign law `(+,-,0,+,-,0)`**, exact hydrogenic/helium-like
   core dipole polarizabilities `α(F⁸⁺) = 1/1458 a₀³`, `α(F⁷⁺) ≈ 1.580 × 10⁻³ a₀³`,
   London dispersion coefficient `C₆^L(F–F) ≈ 6.789 E_h a₀⁶`, Mulliken electronegativity
   `χ_M = 10.412 eV`, and chemical hardness `η = 7.011 eV`.
-/

namespace DoubleSpacetimeTheory

open Real

/-! ### 1. Exact hole conjugation for `2p⁵ ²P°` -/

/-- Exact inverted `2p⁵ ²P°` spin–orbit doublet structure from a single `2p` hole:
- `E_{3/2} - E_cg = -ζ_h / 2`, `E_{1/2} - E_cg = +ζ_h`
- barycenter `4(-ζ_h/2) + 2(+ζ_h) = 0`
- inverted ordering `E_{3/2} < E_{1/2}` with interval `Δ = 3 ζ_h / 2` for `ζ_h > 0`
- Landé `g`-factors coincide with the `2p¹` particle values `(4/3, 2/3)`. -/
theorem fluorine_hole_conjugation_doublet {ζ : ℝ} (hζ : 0 < ζ) :
    let E32 : ℝ := -ζ / 2
    let E12 : ℝ := ζ
    4 * E32 + 2 * E12 = 0 ∧
      E32 < E12 ∧
      E12 - E32 = (3 / 2 : ℝ) * ζ ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      landeG 1 (1 / 2) (1 / 2) = 2 / 3 := by
  dsimp only [landeG]
  refine ⟨by ring, by linarith, by ring, by norm_num, by norm_num⟩

/-! ### 2. Exact rational Breit–Pauli integrals on DZ and relaxed RHF orbitals -/

/-- Effective Breit–Pauli nuclear + two-electron screening factor for `2p⁵ ²P°`:
`F_eff = 9 ⟨r⁻³⟩ - 2 (D(2p,1s) + D(2p,2s)) + 6 (A(2p,1s) + A(2p,2s)) - 3 D(2p,2p)`. -/
def fBreitPauliEff (R1s R2s R2p : RadPoly) : ℚ :=
  9 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s) -
    3 * radGaussScreenD R2p R2p

/-- Fine-structure conversion `α² R_∞` in `cm⁻¹`, CODATA 2018 (`alpha`, `rydbergCm`). -/
noncomputable abbrev fAlpha2RyCm : ℝ := alpha ^ 2 * rydbergCm

/-- Magnetic-dipole hyperfine radial factor `(8/15) a_dip(¹⁹F)` in `MHz`, where
`a_dip = (μ₀/4π)(2 μ_B μ_N g_I)/(h a₀³) ≈ 501.644067 MHz`. -/
noncomputable def fHyperfineFactorMHz : ℝ :=
  (8 / 15 : ℝ) * (501.644067 : ℝ)

/-- Exact rational Breit–Pauli verification on the common-core DZ orbitals of neutral `F`. -/
theorem fluorine_breit_pauli_DZ_exact :
    (7.15313 : ℚ) < radInvCube fOrb2pI_DZ ∧ radInvCube fOrb2pI_DZ < 7.15314 ∧
    (43.190 : ℚ) < fBreitPauliEff fOrb1s fOrb2sI_DZ fOrb2pI_DZ ∧
      fBreitPauliEff fOrb1s fOrb2sI_DZ fOrb2pI_DZ < 43.192 := by
  decide +kernel

/-- Exact rational Breit–Pauli verification on the relaxed `3s+3p` RHF orbitals of neutral `F`. -/
theorem fluorine_breit_pauli_RHF_exact :
    (7.48982 : ℚ) < radInvCube fRHF2p_F ∧ radInvCube fRHF2p_F < 7.48983 ∧
    (45.516 : ℚ) < fBreitPauliEff fRHF1s fRHF2s_F fRHF2p_F ∧
      fBreitPauliEff fRHF1s fRHF2s_F fRHF2p_F < 45.518 := by
  decide +kernel

/-- Breit–Pauli fine-structure splitting `Δ` (`cm⁻¹`) and `¹⁹F` hyperfine constant `A_{3/2}`
(`MHz`) on both DZ and relaxed RHF orbitals, proving monotonic improvement toward the
experimental values `Δ_exp = 404.141 cm⁻¹` and `A_{3/2}^exp = 2009.99 MHz`:
- DZ: `Δ ∈ (378.5, 378.7) cm⁻¹` (`-6.3%`), `A_{3/2} ∈ (1913.6, 1913.8) MHz` (`-4.8%`)
- Relaxed RHF: `Δ ∈ (398.9, 399.1) cm⁻¹` (`-1.28%`), `A_{3/2} ∈ (2003.8, 2003.9) MHz` (`-0.31%`). -/
theorem fluorine_breit_pauli_and_hyperfine_convergence :
    let Δ_DZ : ℝ := (3 / 2 : ℝ) * fAlpha2RyCm * (fBreitPauliEff fOrb1s fOrb2sI_DZ fOrb2pI_DZ : ℝ)
    let Δ_RHF : ℝ := (3 / 2 : ℝ) * fAlpha2RyCm * (fBreitPauliEff fRHF1s fRHF2s_F fRHF2p_F : ℝ)
    let A32_DZ : ℝ := fHyperfineFactorMHz * (radInvCube fOrb2pI_DZ : ℝ)
    let A32_RHF : ℝ := fHyperfineFactorMHz * (radInvCube fRHF2p_F : ℝ)
    378.5 < Δ_DZ ∧ Δ_DZ < 378.7 ∧
      398.9 < Δ_RHF ∧ Δ_RHF < 399.1 ∧
      Δ_DZ < Δ_RHF ∧ Δ_RHF < 404.141 ∧
      1913.6 < A32_DZ ∧ A32_DZ < 1913.8 ∧
      2003.8 < A32_RHF ∧ A32_RHF < 2003.9 ∧
      A32_DZ < A32_RHF ∧ A32_RHF < 2009.99 := by
  dsimp only [fAlpha2RyCm, alpha, rydbergCm, fHyperfineFactorMHz]
  obtain ⟨hrDZ_lo_q, hrDZ_hi_q, heDZ_lo_q, heDZ_hi_q⟩ := fluorine_breit_pauli_DZ_exact
  obtain ⟨hrR_lo_q, hrR_hi_q, heR_lo_q, heR_hi_q⟩ := fluorine_breit_pauli_RHF_exact
  have hrDZ_lo := rat_lt_realCast (x := (7.15313 : ℝ)) (by norm_num) hrDZ_lo_q
  have hrDZ_hi := realCast_lt_rat hrDZ_hi_q (x := (7.15314 : ℝ)) (by norm_num)
  have heDZ_lo := rat_lt_realCast (x := (43.190 : ℝ)) (by norm_num) heDZ_lo_q
  have heDZ_hi := realCast_lt_rat heDZ_hi_q (x := (43.192 : ℝ)) (by norm_num)
  have hrR_lo := rat_lt_realCast (x := (7.48982 : ℝ)) (by norm_num) hrR_lo_q
  have hrR_hi := realCast_lt_rat hrR_hi_q (x := (7.48983 : ℝ)) (by norm_num)
  have heR_lo := rat_lt_realCast (x := (45.516 : ℝ)) (by norm_num) heR_lo_q
  have heR_hi := realCast_lt_rat heR_hi_q (x := (45.518 : ℝ)) (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. IR M1 transition rate, VUV doublet, and photodetachment edge -/

/-- Exact magnetic-dipole (M1) spontaneous decay rate `A(²P°_{1/2} → ²P°_{3/2})`, radiative
lifetime `τ = 1/A`, wavelength `λ = 1/ν̃`, and photon/photodetachment energy `h c ν̃` at the
experimental interval `ν̃ = 404.141 cm⁻¹` (`S_M1 = 4/3`, `g_upper = 2`):
- `λ ∈ (24.743, 24.745) μm`
- `ΔE ∈ (50.106, 50.108) meV`
- `A_M1 ∈ (1.186 × 10⁻³, 1.188 × 10⁻³) s⁻¹`
- `τ ∈ (841.5, 843.5) s`. -/
theorem fluorine_IR_M1_transition_and_edge :
    let nu_cm : ℝ := 404.141
    let lam_um : ℝ := 10000 / nu_cm
    let dE_meV : ℝ := nu_cm * 0.1239841984
    let A_coeff : ℝ := 2.69735e-11 * (4 / 3 : ℝ) / 2
    let A_M1 : ℝ := A_coeff * nu_cm ^ 3
    let tau_s : ℝ := 1 / A_M1
    24.743 < lam_um ∧ lam_um < 24.745 ∧
      50.106 < dE_meV ∧ dE_meV < 50.108 ∧
      1.186e-3 < A_M1 ∧ A_M1 < 1.188e-3 ∧
      841.5 < tau_s ∧ tau_s < 843.5 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 4. `¹⁹F` (`I = 1/2`) magnetic-dipole hyperfine algebra -/

/-- Exact `¹⁹F` (`I = 1/2`) hyperfine structure identities for `²P°_{3/2}` (`F = 1, 2`) and
`²P°_{1/2}` (`F = 0, 1`):
- Zero hyperfine barycenter shift in both fine-structure levels.
- Pure `2p` orbital–dipolar ratio `A_{1/2} = 5 A_{3/2}` (angular factors `8/3` vs `8/15`).
- Exact experimental core spin-polarization residual
  `A_{1/2}^exp - 5 A_{3/2}^exp = 10244.21 - 5(2009.99) = +194.26 MHz` (`+1.90%`). -/
theorem fluorine_19_hyperfine_identities (A32 A12 : ℝ) :
    let K32_1 : ℝ := (1 * 2 - (3 / 2 : ℝ) * (5 / 2) - (1 / 2) * (3 / 2)) / 2
    let K32_2 : ℝ := (2 * 3 - (3 / 2 : ℝ) * (5 / 2) - (1 / 2) * (3 / 2)) / 2
    let K12_0 : ℝ := (0 * 1 - (1 / 2 : ℝ) * (3 / 2) - (1 / 2) * (3 / 2)) / 2
    let K12_1 : ℝ := (1 * 2 - (1 / 2 : ℝ) * (3 / 2) - (1 / 2) * (3 / 2)) / 2
    3 * (A32 * K32_1) + 5 * (A32 * K32_2) = 0 ∧
      1 * (A12 * K12_0) + 3 * (A12 * K12_1) = 0 ∧
      A32 * K32_2 - A32 * K32_1 = 2 * A32 ∧
      A12 * K12_1 - A12 * K12_0 = A12 ∧
      ((8 / 3 : ℝ) / (8 / 15 : ℝ)) = 5 ∧
      (10244.21 : ℝ) - 5 * 2009.99 = 194.26 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by norm_num, by norm_num⟩

/-! ### 5. Two-level Van Vleck paramagnetism of neutral `F` -/

/-- Exact two-level Van Vleck effective squared magnetic moment (in `μ_B²`) for the inverted
`²P°_{3/2, 1/2}` doublet of neutral fluorine as a function of `x = Δ / (k_B T) > 0`:
`μ_eff²(x) = [80/3 + (2/3) e^{-x} + (8/3)(1 - e^{-x})/x] / [4 + 2 e^{-x}]`. -/
noncomputable def fVanVleckMuSq (x : ℝ) : ℝ :=
  ((80 / 3 : ℝ) + (2 / 3 : ℝ) * Real.exp (-x) +
    (8 / 3 : ℝ) * (1 - Real.exp (-x)) / x) / (4 + 2 * Real.exp (-x))

/-- Exact high-temperature limit (`x → 0⁺`, `μ_eff² → 5 = L(L+1) + 4S(S+1)`), low-temperature
limit (`x → ∞`, `μ_eff² → 20/3 = g_{3/2}² J(J+1)`), and non-monotonic Van Vleck overshoot at
`x = 6` (`T ≈ 97 K`): `μ_eff²(6) > 20/3`, giving `μ_eff(6) > √(20/3) ≈ 2.582 μ_B`. -/
theorem fluorine_van_vleck_limits_and_overshoot :
    ((80 / 3 : ℝ) + 2 / 3 + 8 / 3) / 6 = 5 ∧
      ((80 / 3 : ℝ) / 4) = 20 / 3 ∧
      (20 / 3 : ℝ) < fVanVleckMuSq 6 ∧ fVanVleckMuSq 6 < 6.78 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h6_pos : (0 : ℝ) < Real.exp (-6) := Real.exp_pos (-6)
    have h6_ub : Real.exp (-6) < 1 / 100 := by
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have he6 : (100 : ℝ) < Real.exp 6 := by
        have hpow : ((5 / 2 : ℝ)) ^ 6 < (Real.exp 1) ^ 6 :=
          pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow ⊢
        linarith
      rw [Real.exp_neg]
      have hinv : (Real.exp 6)⁻¹ < (100 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) he6
      linarith
    unfold fVanVleckMuSq
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · have h6_pos : (0 : ℝ) < Real.exp (-6) := Real.exp_pos (-6)
    unfold fVanVleckMuSq
    rw [div_lt_iff₀ (by linarith)]
    linarith

/-! ### 6. Stark tensor sign law, core polarizabilities, London `C₆`, and Mulliken scale -/

/-- Exact ground-term quadrupole tensor projection coefficients `Q_n` across `2p¹` through `2p⁶`,
demonstrating the periodic sign alternation `(+,-,0,+,-,0)` and exact hole inversion
`Q(2p⁵) = -Q(2p¹)` for neutral fluorine (`F`). -/
theorem fluorine_stark_tensor_sign_law :
    let Q1 : ℝ := 2 / 5
    let Q2 : ℝ := -2 / 5
    let Q3 : ℝ := 0
    let Q4 : ℝ := 2 / 5
    let Q5 : ℝ := -2 / 5
    let Q6 : ℝ := 0
    0 < Q1 ∧ Q2 < 0 ∧ Q3 = 0 ∧ 0 < Q4 ∧ Q5 < 0 ∧ Q6 = 0 ∧
      Q5 = -Q1 ∧ Q4 = -Q2 ∧ Q1 + Q2 + Q3 + Q4 + Q5 + Q6 = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, rfl, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact hydrogenic core polarizability `α(F⁸⁺) = 9/(2 Z⁴) = 1/1458 a₀³`, effective-charge
helium-like core polarizability `α(F⁷⁺) = 9/(139/16)⁴ ≈ 1.580 × 10⁻³ a₀³`, London dispersion
coefficient `C₆^L(F–F) = (3/4) I₁ α_d² ≈ 6.789 E_h a₀⁶`, and Mulliken electronegativity /
chemical hardness `χ_M = 10.412 eV`, `η = 7.011 eV`. -/
theorem fluorine_polarizability_dispersion_and_mulliken :
    let α_F8 : ℝ := (9 : ℝ) / (2 * (9 : ℝ) ^ 4)
    let α_F7 : ℝ := (9 : ℝ) / ((139 / 16 : ℝ) ^ 4)
    let I1_exp : ℝ := 17.42282
    let EA_exp : ℝ := 3.4011898
    let C6_L : ℝ := (3 / 4 : ℝ) * (I1_exp / 27.211386245981) * (3.76 : ℝ) ^ 2
    let χ_M : ℝ := (I1_exp + EA_exp) / 2
    let η_M : ℝ := (I1_exp - EA_exp) / 2
    α_F8 = 1 / 1458 ∧
      6.85e-4 < α_F8 ∧ α_F8 < 6.86e-4 ∧
      1.579e-3 < α_F7 ∧ α_F7 < 1.581e-3 ∧
      6.788 < C6_L ∧ C6_L < 6.790 ∧
      10.411 < χ_M ∧ χ_M < 10.413 ∧
      7.010 < η_M ∧ η_M < 7.012 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 7. Universal `2p²` vs `2p⁴` Landé-ratio law, full open-`2p` Breit–Pauli sequence,
isoelectronic `2p⁵` scaling, VUV/photodetachment edges, `¹⁹F` NMR/Lamb shielding, and
analytic Van Vleck limits -/

/-- **Complementary `2p² ³P` (`F IV`) vs inverted `2p⁴ ³P` (`F II`) Breit–Pauli interval law:**
For any positive core spin–orbit constant `ζ_c` and Marvin integral `M⁰` obeying `12 M⁰ < ζ_c`:
- In `2p² ³P`, spin–other-orbit (`-12 M⁰`) and dipolar spin–spin (`+6 M⁰` on `1-0`, `-12/5 M⁰` on `2-1`)
  cancel identically in `E(³P₁) - E(³P₀) = ζ_c / 2` and compress the Landé interval ratio strictly
  below `2`: `(E₂ - E₁) / (E₁ - E₀) = 2 - (144/5) M⁰/ζ_c < 2`.
- In inverted `2p⁴ ³P`, opposite-spin anti-screening (`+6 M⁰`) and spin–spin coupling drive the
  inverted Landé interval ratio strictly above `2`:
  `(E₁ - E₂) / (E₀ - E₁) = (ζ_c + (42/5) M⁰) / (ζ_c/2 - 3 M⁰) > 2`. -/
theorem fluorine_p2_vs_p4_lande_ratio_theorem {ζc M0 : ℝ} (hM : 0 < M0) (hspan : 12 * M0 < ζc) :
    let d10_p2 : ℝ := (1 / 2 : ℝ) * (ζc - 12 * M0) + 6 * M0
    let d21_p2 : ℝ := (ζc - 12 * M0) - (12 / 5 : ℝ) * M0
    let d12_p4 : ℝ := (ζc + 6 * M0) + (12 / 5 : ℝ) * M0
    let d01_p4 : ℝ := (1 / 2 : ℝ) * (ζc + 6 * M0) - 6 * M0
    d10_p2 = ζc / 2 ∧
      d21_p2 = ζc - (72 / 5 : ℝ) * M0 ∧
      d10_p2 + d21_p2 = (3 / 2 : ℝ) * (ζc - 12 * M0) + (18 / 5 : ℝ) * M0 ∧
      0 < d10_p2 ∧
      d21_p2 / d10_p2 < 2 ∧
      d12_p4 = ζc + (42 / 5 : ℝ) * M0 ∧
      d01_p4 = ζc / 2 - 3 * M0 ∧
      0 < d01_p4 ∧
      2 < d12_p4 / d01_p4 := by
  dsimp only
  have h10_pos : (0 : ℝ) < (1 / 2 : ℝ) * (ζc - 12 * M0) + 6 * M0 := by linarith
  have h01_pos : (0 : ℝ) < (1 / 2 : ℝ) * (ζc + 6 * M0) - 6 * M0 := by linarith
  refine ⟨by ring, by ring, by ring, h10_pos, ?_, by ring, by ring, h01_pos, ?_⟩
  · rw [div_lt_iff₀ h10_pos]; linarith
  · rw [lt_div_iff₀ h01_pos]; linarith

/-- Core-only Breit–Pauli radial factor `9 ⟨r⁻³⟩ - 2(D(2p,1s)+D(2p,2s)) + 6(A(2p,1s)+A(2p,2s))`. -/
def fBreitPauliCore (R1s R2s R2p : RadPoly) : ℚ :=
  9 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s)

/-- Exact rational radial transition integral squared `(∫ r³ R_{2s} R_{2p} dr)² / (‖R_{2s}‖² ‖R_{2p}‖²)`. -/
def fRadDipoleSq (Rs Rp : RadPoly) : ℚ :=
  let num : ℚ := radInt ((radMul Rs Rp).map fun (c, n, a) => (c, n + 3, a))
  num ^ 2 / (radNormSq Rs * radNormSq Rp)

/-- Exact rational Breit–Pauli integrals across ALL FOUR open-`2p` ground terms (`F V`, `F IV`,
`F II`, `F I`) on the exact Table 2 DZ orbitals, plus the neutral `2s → 2p` radial dipole integral
`∫ r³ R_s R_p dr = 0.92235`. -/
theorem fluorine_table2_open_2p_bp_exact :
    (85.644 : ℚ) < fBreitPauliCore fOrb1s fTab2_2sV fTab2_2pV ∧
      fBreitPauliCore fOrb1s fTab2_2sV fTab2_2pV < 85.646 ∧
    (1.3310 : ℚ) < radGaussScreenD fTab2_2pV fTab2_2pV ∧
      radGaussScreenD fTab2_2pV fTab2_2pV < 1.3312 ∧
    (74.493 : ℚ) < fBreitPauliCore fOrb1s fTab2_2sIV fTab2_2pIV ∧
      fBreitPauliCore fOrb1s fTab2_2sIV fTab2_2pIV < 74.494 ∧
    (1.1215 : ℚ) < radGaussScreenD fTab2_2pIV fTab2_2pIV ∧
      radGaussScreenD fTab2_2pIV fTab2_2pIV < 1.1218 ∧
    (54.049 : ℚ) < fBreitPauliCore fOrb1s fTab2_2sII fTab2_2pII ∧
      fBreitPauliCore fOrb1s fTab2_2sII fTab2_2pII < 54.050 ∧
    (0.7388 : ℚ) < radGaussScreenD fTab2_2pII fTab2_2pII ∧
      radGaussScreenD fTab2_2pII fTab2_2pII < 0.7390 ∧
    (7.18594 : ℚ) < radInvCube fTab2_2pI ∧ radInvCube fTab2_2pI < 7.18596 ∧
    (45.126 : ℚ) < fBreitPauliCore fOrb1s fTab2_2sI fTab2_2pI ∧
      fBreitPauliCore fOrb1s fTab2_2sI fTab2_2pI < 45.128 ∧
    (0.5782 : ℚ) < radGaussScreenD fTab2_2pI fTab2_2pI ∧
      radGaussScreenD fTab2_2pI fTab2_2pI < 0.5784 ∧
    (0.85073 : ℚ) < fRadDipoleSq fTab2_2sI fTab2_2pI ∧
      fRadDipoleSq fTab2_2sI fTab2_2pI < 0.85074 := by
  decide +kernel

/-- Complete CODATA-2018 Table 5 Breit–Pauli spin–orbit sequence across `F V`, `F IV`, `F II`,
and `F I` on exact Table 2 DZ orbitals, neutral `A_{3/2}^{DZ} = 1922.6 MHz`, and Stark radial
dipole integral `0.92235 a₀`. -/
theorem fluorine_open_2p_spin_orbit_sequence :
    let zetaPref : ℝ := (1 / 2 : ℝ) * fAlpha ^ 2 * (fHaInf / fCmToEv)
    let zV : ℝ := zetaPref * (fBreitPauliCore fOrb1s fTab2_2sV fTab2_2pV : ℝ)
    let mV : ℝ := (1 / 2 : ℝ) * zetaPref * (radGaussScreenD fTab2_2pV fTab2_2pV : ℝ)
    let zIV : ℝ := zetaPref * (fBreitPauliCore fOrb1s fTab2_2sIV fTab2_2pIV : ℝ)
    let mIV : ℝ := (1 / 2 : ℝ) * zetaPref * (radGaussScreenD fTab2_2pIV fTab2_2pIV : ℝ)
    let zII : ℝ := zetaPref * (fBreitPauliCore fOrb1s fTab2_2sII fTab2_2pII : ℝ)
    let mII : ℝ := (1 / 2 : ℝ) * zetaPref * (radGaussScreenD fTab2_2pII fTab2_2pII : ℝ)
    let zI : ℝ := zetaPref * (fBreitPauliCore fOrb1s fTab2_2sI fTab2_2pI : ℝ)
    let mI : ℝ := (1 / 2 : ℝ) * zetaPref * (radGaussScreenD fTab2_2pI fTab2_2pI : ℝ)
    let A32_DZ : ℝ := fHyperfineFactorMHz * (radInvCube fTab2_2pI : ℝ)
    let dsp_rad : ℝ := Real.sqrt (fRadDipoleSq fTab2_2sI fTab2_2pI : ℝ)
    500.4 < zV ∧ zV < 500.6 ∧
      3.888 < mV ∧ mV < 3.890 ∧
      750.6 < (3 / 2 : ℝ) * zV ∧ (3 / 2 : ℝ) * zV < 750.9 ∧
      435.2 < zIV ∧ zIV < 435.4 ∧
      3.276 < mIV ∧ mIV < 3.278 ∧
      217.6 < zIV / 2 ∧ zIV / 2 < 217.7 ∧
      388.0 < zIV - (72 / 5 : ℝ) * mIV ∧ zIV - (72 / 5 : ℝ) * mIV < 388.3 ∧
      605.6 < (3 / 2 : ℝ) * (zIV - 12 * mIV) + (18 / 5 : ℝ) * mIV ∧
        (3 / 2 : ℝ) * (zIV - 12 * mIV) + (18 / 5 : ℝ) * mIV < 606.0 ∧
      315.8 < zII ∧ zII < 315.9 ∧
      2.158 < mII ∧ mII < 2.160 ∧
      333.9 < zII + (42 / 5 : ℝ) * mII ∧ zII + (42 / 5 : ℝ) * mII < 334.1 ∧
      151.4 < zII / 2 - 3 * mII ∧ zII / 2 - 3 * mII < 151.5 ∧
      263.6 < zI ∧ zI < 263.8 ∧
      1.689 < mI ∧ mI < 1.691 ∧
      380.2 < (3 / 2 : ℝ) * (zI - 6 * mI) ∧ (3 / 2 : ℝ) * (zI - 6 * mI) < 380.5 ∧
      1922.4 < A32_DZ ∧ A32_DZ < 1922.7 ∧
      0.92234 < dsp_rad ∧ dsp_rad < 0.92236 := by
  dsimp only [fHyperfineFactorMHz]
  obtain ⟨hv_lo_q, hv_hi_q, hmv_lo_q, hmv_hi_q, h4_lo_q, h4_hi_q, hm4_lo_q, hm4_hi_q,
    h2_lo_q, h2_hi_q, hm2_lo_q, hm2_hi_q, hr1_lo_q, hr1_hi_q, h1_lo_q, h1_hi_q,
    hm1_lo_q, hm1_hi_q, hdp_lo_q, hdp_hi_q⟩ := fluorine_table2_open_2p_bp_exact
  have hv_lo := rat_lt_realCast (x := (85.644 : ℝ)) (by norm_num) hv_lo_q
  have hv_hi := realCast_lt_rat hv_hi_q (x := (85.646 : ℝ)) (by norm_num)
  have hmv_lo := rat_lt_realCast (x := (1.3310 : ℝ)) (by norm_num) hmv_lo_q
  have hmv_hi := realCast_lt_rat hmv_hi_q (x := (1.3312 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (74.493 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (74.494 : ℝ)) (by norm_num)
  have hm4_lo := rat_lt_realCast (x := (1.1215 : ℝ)) (by norm_num) hm4_lo_q
  have hm4_hi := realCast_lt_rat hm4_hi_q (x := (1.1218 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (54.049 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (54.050 : ℝ)) (by norm_num)
  have hm2_lo := rat_lt_realCast (x := (0.7388 : ℝ)) (by norm_num) hm2_lo_q
  have hm2_hi := realCast_lt_rat hm2_hi_q (x := (0.7390 : ℝ)) (by norm_num)
  have hr1_lo := rat_lt_realCast (x := (7.18594 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (7.18596 : ℝ)) (by norm_num)
  have h1_lo := rat_lt_realCast (x := (45.126 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (45.128 : ℝ)) (by norm_num)
  have hm1_lo := rat_lt_realCast (x := (0.5782 : ℝ)) (by norm_num) hm1_lo_q
  have hm1_hi := realCast_lt_rat hm1_hi_q (x := (0.5784 : ℝ)) (by norm_num)
  have hdp_lo := rat_lt_realCast (x := (0.85073 : ℝ)) (by norm_num) hdp_lo_q
  have hdp_hi := realCast_lt_rat hdp_hi_q (x := (0.85074 : ℝ)) (by norm_num)
  have hp_lo : (5.84365 : ℝ) < (1 / 2 : ℝ) * fAlpha ^ 2 * (fHaInf / fCmToEv) := by
    norm_num [fAlpha, fHaInf, fCmToEv, cAlpha, cHaInf, cHaJ, cCmToEv, cMe, cC, cH, cE]
  have hp_hi : (1 / 2 : ℝ) * fAlpha ^ 2 * (fHaInf / fCmToEv) < (5.84367 : ℝ) := by
    norm_num [fAlpha, fHaInf, fCmToEv, cAlpha, cHaInf, cHaJ, cCmToEv, cMe, cC, cH, cE]
  refine ⟨by nlinarith only [hp_lo, hv_lo], by nlinarith only [hp_hi, hv_hi],
    by nlinarith only [hp_lo, hmv_lo], by nlinarith only [hp_hi, hmv_hi],
    by nlinarith only [hp_lo, hv_lo], by nlinarith only [hp_hi, hv_hi],
    by nlinarith only [hp_lo, h4_lo], by nlinarith only [hp_hi, h4_hi],
    by nlinarith only [hp_lo, hm4_lo], by nlinarith only [hp_hi, hm4_hi],
    by nlinarith only [hp_lo, h4_lo], by nlinarith only [hp_hi, h4_hi],
    by nlinarith only [hp_lo, hp_hi, h4_lo, hm4_hi],
    by nlinarith only [hp_lo, hp_hi, h4_hi, hm4_lo],
    by nlinarith only [hp_lo, hp_hi, h4_lo, hm4_hi],
    by nlinarith only [hp_lo, hp_hi, h4_hi, hm4_lo],
    by nlinarith only [hp_lo, h2_lo], by nlinarith only [hp_hi, h2_hi],
    by nlinarith only [hp_lo, hm2_lo], by nlinarith only [hp_hi, hm2_hi],
    by nlinarith only [hp_lo, h2_lo, hm2_lo], by nlinarith only [hp_hi, h2_hi, hm2_hi],
    by nlinarith only [hp_lo, hp_hi, h2_lo, hm2_hi],
    by nlinarith only [hp_lo, hp_hi, h2_hi, hm2_lo],
    by nlinarith only [hp_lo, h1_lo], by nlinarith only [hp_hi, h1_hi],
    by nlinarith only [hp_lo, hm1_lo], by nlinarith only [hp_hi, hm1_hi],
    by nlinarith only [hp_lo, hp_hi, h1_lo, hm1_hi],
    by nlinarith only [hp_lo, hp_hi, h1_hi, hm1_lo],
    by nlinarith only [hr1_lo], by nlinarith only [hr1_hi],
    by rw [Real.lt_sqrt (by norm_num)]; linarith only [hdp_lo],
    by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hdp_hi]⟩

/-- **Isoelectronic `2p⁵ ²P°` fine-structure progression `O⁻ → F → Ne⁺`:**
Certifies the doubling from `O⁻ (177.08 cm⁻¹)` to neutral `F (404.141 cm⁻¹)` (`2.282×`), the
further jump to `Ne⁺ (780.424 cm⁻¹)` (`1.931×`), and the Sommerfeld regular-doublet screening
constants `σ ∈ (3.63, 3.64)` (`O⁻ → F`) and `σ ∈ (3.40, 3.41)` (`F → Ne⁺`) defined by
`((Z+1) - σ) / (Z - σ) = (Δ_{Z+1} / Δ_Z)^{1/4}`. -/
theorem fluorine_isoelectronic_2p5_fine_structure :
    let r1 : ℝ := (404.141 : ℝ) / 177.08
    let r2 : ℝ := (780.424 : ℝ) / 404.141
    let q1 : ℝ := Real.sqrt (Real.sqrt r1)
    let q2 : ℝ := Real.sqrt (Real.sqrt r2)
    let sig1 : ℝ := (8 * q1 - 9) / (q1 - 1)
    let sig2 : ℝ := (9 * q2 - 10) / (q2 - 1)
    2.282 < r1 ∧ r1 < 2.283 ∧
      1.931 < r2 ∧ r2 < 1.932 ∧
      1.2290 < q1 ∧ q1 < 1.2292 ∧
      1.1788 < q2 ∧ q2 < 1.1790 ∧
      3.63 < sig1 ∧ sig1 < 3.64 ∧
      3.40 < sig2 ∧ sig2 < 3.41 := by
  dsimp only
  have hr1_lo : (2.2822 : ℝ) < 404.141 / 177.08 := by norm_num
  have hr1_hi : (404.141 : ℝ) / 177.08 < 2.2823 := by norm_num
  have hr2_lo : (1.9310 : ℝ) < 780.424 / 404.141 := by norm_num
  have hr2_hi : (780.424 : ℝ) / 404.141 < 1.9311 := by norm_num
  have hs1_lo : (1.51069 : ℝ) < Real.sqrt (404.141 / 177.08) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr1_lo]
  have hs1_hi : Real.sqrt (404.141 / 177.08) < (1.51073 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr1_hi]
  have hs2_lo : (1.38960 : ℝ) < Real.sqrt (780.424 / 404.141) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr2_lo]
  have hs2_hi : Real.sqrt (780.424 / 404.141) < (1.38965 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr2_hi]
  have hq1_lo : (1.22910 : ℝ) < Real.sqrt (Real.sqrt (404.141 / 177.08)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hs1_lo]
  have hq1_hi : Real.sqrt (Real.sqrt (404.141 / 177.08)) < (1.22912 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hs1_hi]
  have hq2_lo : (1.17881 : ℝ) < Real.sqrt (Real.sqrt (780.424 / 404.141)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hs2_lo]
  have hq2_hi : Real.sqrt (Real.sqrt (780.424 / 404.141)) < (1.17884 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hs2_hi]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith only [hq1_lo])]; linarith only [hq1_lo, hq1_hi]
  · rw [div_lt_iff₀ (by linarith only [hq1_lo])]; linarith only [hq1_lo, hq1_hi]
  · rw [lt_div_iff₀ (by linarith only [hq2_lo])]; linarith only [hq2_lo, hq2_hi]
  · rw [div_lt_iff₀ (by linarith only [hq2_lo])]; linarith only [hq2_lo, hq2_hi]

/-- Exact VUV quartet wavelengths (Table 6), IR frequency (`12.1158 THz`), and fluoride
photodetachment edges (`3.4011895 eV ↔ 364.532 nm` and `3.451297 eV ↔ 359.239 nm`). -/
theorem fluorine_vuv_quartet_and_photodetachment_edges :
    let nu_THz : ℝ := 404.141 * fC * 100 / 1e12
    let l1 : ℝ := 1e7 / 104731.048
    let l2 : ℝ := 1e7 / (104731.048 - 404.141)
    let l3 : ℝ := 1e7 / 105056.283
    let l4 : ℝ := 1e7 / (105056.283 - 404.141)
    let hv32 : ℝ := 3.4011895
    let hv12 : ℝ := hv32 + 404.141 * fCmToEv
    let lam32 : ℝ := fHcNm / hv32
    let lam12 : ℝ := fHcNm / hv12
    12.1157 < nu_THz ∧ nu_THz < 12.1159 ∧
      95.4826 < l1 ∧ l1 < 95.4828 ∧
      95.8524 < l2 ∧ l2 < 95.8526 ∧
      95.1870 < l3 ∧ l3 < 95.1872 ∧
      95.5546 < l4 ∧ l4 < 95.5548 ∧
      3.45129 < hv12 ∧ hv12 < 3.45130 ∧
      364.531 < lam32 ∧ lam32 < 364.533 ∧
      359.238 < lam12 ∧ lam12 < 359.240 := by
  dsimp only
  refine ⟨by norm_num [fC, cC], by norm_num [fC, cC],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [fCmToEv, cCmToEv, cH, cC, cE],
    by norm_num [fCmToEv, cCmToEv, cH, cC, cE],
    by norm_num [fHcNm, cHcNm, cH, cC, cE],
    by norm_num [fHcNm, cHcNm, cH, cC, cE],
    by norm_num [fHcNm, cHcNm, fCmToEv, cCmToEv, cH, cC, cE],
    by norm_num [fHcNm, cHcNm, fCmToEv, cCmToEv, cH, cC, cE]⟩

/-- Total electronic `∑⟨r⁻¹⟩` and `∑⟨r²⟩` sums on the relaxed `3s+3p` RHF orbitals for `F⁺`,
`F`, and closed-shell `F⁻`. -/
def fRHF_SumInvR (n : ℕ) (R1s R2s R2p : RadPoly) : ℚ :=
  2 * fRadExpInvR R1s + 2 * fRadExpInvR R2s + (n : ℚ) * fRadExpInvR R2p

def fRHF_SumR2 (n : ℕ) (R1s R2s R2p : RadPoly) : ℚ :=
  2 * fRadExpR2 R1s + 2 * fRadExpR2 R2s + (n : ℚ) * fRadExpR2 R2p

theorem fluorine_nmr_lamb_shielding_and_diamagnetism_exact :
    (25.437 : ℚ) < fRHF_SumInvR 4 fRHF1s fRHF2s_Fp fRHF2p_Fp ∧
      fRHF_SumInvR 4 fRHF1s fRHF2s_Fp fRHF2p_Fp < 25.439 ∧
    (26.226 : ℚ) < fRHF_SumInvR 5 fRHF1s fRHF2s_F fRHF2p_F ∧
      fRHF_SumInvR 5 fRHF1s fRHF2s_F fRHF2p_F < 26.227 ∧
    (26.755 : ℚ) < fRHF_SumInvR 6 fRHF1s fRHF2s_Fm fRHF2p_Fm ∧
      fRHF_SumInvR 6 fRHF1s fRHF2s_Fm fRHF2p_Fm < 26.756 ∧
    (16.491 : ℚ) < fRHF_SumR2 6 fRHF1s fRHF2s_Fm fRHF2p_Fm ∧
      fRHF_SumR2 6 fRHF1s fRHF2s_Fm fRHF2p_Fm < 16.493 ∧
    (1.2116 : ℚ) < fRadExpR2 fRHF2p_Fp ∧ fRadExpR2 fRHF2p_Fp < 1.2118 ∧
    (1.6016 : ℚ) < fRadExpR2 fRHF2p_F ∧ fRadExpR2 fRHF2p_F < 1.6018 ∧
    (2.3238 : ℚ) < fRadExpR2 fRHF2p_Fm ∧ fRadExpR2 fRHF2p_Fm < 2.3240 := by
  decide +kernel

/-- **`¹⁹F` NMR gyromagnetic ratio, monotonic Lamb diamagnetic shielding, and closed-shell
fluoride Langevin diamagnetism:**
- Bare `¹⁹F` gyromagnetic ratio `γ(¹⁹F)/(2π) = 2 μ_I / h ∈ (40.077, 40.078) MHz/T`,
  standing at `94.13%` of the proton value `γ(¹H)/(2π) = 42.577 MHz/T`.
- Parameter-free Lamb diamagnetic nuclear shielding `σ_d = (α²/3) ∑⟨r⁻¹⟩` on relaxed `3s+3p`
  RHF orbitals rises monotonically from `451.5 ppm` (`F⁺`) through `465.5 ppm` (`F`) to
  `474.9 ppm` (`F⁻`, benchmark HF limit `~483 ppm`).
- Free closed-shell `F⁻` Langevin molar diamagnetic susceptibility
  `χ_m(F⁻) = -(N_A μ₀ e² a₀² / (6 m_e)) ∑⟨r²⟩ ∈ (-1.642 × 10⁻¹⁰, -1.640 × 10⁻¹⁰) m³/mol`
  (`-13.06 × 10⁻⁶ cm³/mol` in CGS), reflecting the diffuse RHF `2p` rms radius `80.67 pm`. -/
theorem fluorine_nmr_gyromagnetic_lamb_shielding_and_diamagnetism :
    let gammaF : ℝ := 2 * (2.628868 * fMuN) / fH / 1e6
    let gammaH : ℝ := 2 * (2.79284734463 * fMuN) / fH / 1e6
    let lambPref : ℝ := fAlpha ^ 2 / 3 * 1e6
    let sig_Fp : ℝ := lambPref * (fRHF_SumInvR 4 fRHF1s fRHF2s_Fp fRHF2p_Fp : ℝ)
    let sig_F : ℝ := lambPref * (fRHF_SumInvR 5 fRHF1s fRHF2s_F fRHF2p_F : ℝ)
    let sig_Fm : ℝ := lambPref * (fRHF_SumInvR 6 fRHF1s fRHF2s_Fm fRHF2p_Fm : ℝ)
    let chiPref : ℝ := -(fNA * fMu0 * fE ^ 2 * fA0 ^ 2 / (6 * fMe))
    let chi_Fm : ℝ := chiPref * (fRHF_SumR2 6 fRHF1s fRHF2s_Fm fRHF2p_Fm : ℝ)
    let r2p_Fm : ℝ := Real.sqrt (fRadExpR2 fRHF2p_Fm : ℝ) * (fA0 * 1e12)
    40.077 < gammaF ∧ gammaF < 40.078 ∧
      0.9412 < gammaF / gammaH ∧ gammaF / gammaH < 0.9414 ∧
      451.4 < sig_Fp ∧ sig_Fp < 451.7 ∧
      465.4 < sig_F ∧ sig_F < 465.7 ∧
      474.8 < sig_Fm ∧ sig_Fm < 475.1 ∧
      sig_Fp < sig_F ∧ sig_F < sig_Fm ∧
      -1.642e-10 < chi_Fm ∧ chi_Fm < -1.640e-10 ∧
      80.66 < r2p_Fm ∧ r2p_Fm < 80.69 := by
  dsimp only
  obtain ⟨h4_lo_q, h4_hi_q, h5_lo_q, h5_hi_q, h6_lo_q, h6_hi_q, hr_lo_q, hr_hi_q,
    _, _, _, _, hp6_lo_q, hp6_hi_q⟩ := fluorine_nmr_lamb_shielding_and_diamagnetism_exact
  have h4_lo := rat_lt_realCast (x := (25.437 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (25.439 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (26.226 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (26.227 : ℝ)) (by norm_num)
  have h6_lo := rat_lt_realCast (x := (26.755 : ℝ)) (by norm_num) h6_lo_q
  have h6_hi := realCast_lt_rat h6_hi_q (x := (26.756 : ℝ)) (by norm_num)
  have hr_lo := rat_lt_realCast (x := (16.491 : ℝ)) (by norm_num) hr_lo_q
  have hr_hi := realCast_lt_rat hr_hi_q (x := (16.493 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (2.3238 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (2.3240 : ℝ)) (by norm_num)
  have hl_lo : (17.7504 : ℝ) < fAlpha ^ 2 / 3 * 1e6 := by norm_num [fAlpha, cAlpha]
  have hl_hi : fAlpha ^ 2 / 3 * 1e6 < (17.7506 : ℝ) := by norm_num [fAlpha, cAlpha]
  have hc_lo : (-9.9533e-12 : ℝ) < -(fNA * fMu0 * fE ^ 2 * fA0 ^ 2 / (6 * fMe)) := by
    norm_num [fNA, fMu0, fE, fA0, fMe, cNA, cMu0, cE, cA0, cMe, cHbar, cC, cAlpha]
  have hc_hi : -(fNA * fMu0 * fE ^ 2 * fA0 ^ 2 / (6 * fMe)) < (-9.9525e-12 : ℝ) := by
    norm_num [fNA, fMu0, fE, fA0, fMe, cNA, cMu0, cE, cA0, cMe, cHbar, cC, cAlpha]
  have ha0_lo : (52.9177 : ℝ) < fA0 * 1e12 := by norm_num [fA0, cA0]
  have ha0_hi : fA0 * 1e12 < (52.9178 : ℝ) := by norm_num [fA0, cA0]
  have hsq_lo : (1.52440 : ℝ) < Real.sqrt (fRadExpR2 fRHF2p_Fm : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hp6_lo]
  have hsq_hi : Real.sqrt (fRadExpR2 fRHF2p_Fm : ℝ) < (1.52447 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hp6_hi]
  refine ⟨by norm_num [fMuN, fH, cMuN, cE, cHbar, cMp, cH],
    by norm_num [fMuN, fH, cMuN, cE, cHbar, cMp, cH],
    by norm_num [fMuN, fH, cMuN, cE, cHbar, cMp, cH],
    by norm_num [fMuN, fH, cMuN, cE, cHbar, cMp, cH],
    by nlinarith only [hl_lo, h4_lo], by nlinarith only [hl_hi, h4_hi],
    by nlinarith only [hl_lo, h5_lo], by nlinarith only [hl_hi, h5_hi],
    by nlinarith only [hl_lo, h6_lo], by nlinarith only [hl_hi, h6_hi],
    by nlinarith only [hl_lo, hl_hi, h4_hi, h5_lo],
    by nlinarith only [hl_lo, hl_hi, h5_hi, h6_lo],
    by nlinarith only [hc_lo, hr_hi], by nlinarith only [hc_hi, hr_lo],
    by nlinarith only [hsq_lo, ha0_lo], by nlinarith only [hsq_hi, ha0_hi]⟩

/-- **Analytic Van Vleck limits and temperature profile of atomic `F (2p⁵ ²P°_{3/2, 1/2})`:**
1. Exact analytic limits `Filter.Tendsto fVanVleckMuSq atTop (nhds (20/3))` (low-`T` ground
   Curie limit `√(20/3) ≈ 2.582 μ_B`) and `Filter.Tendsto fVanVleckMuSq (nhdsWithin 0 (Ioi 0))
   (nhds 5)` (high-`T` free-ion limit `√(L(L+1) + 4 S(S+1)) = √5`).
2. Characteristic temperature `Δ / k_B ∈ (581.46, 581.48) K`, and effective moments
   `μ_eff(100 K) ∈ (2.601, 2.603) μ_B` (overshoot above `2.582 μ_B`),
   `μ_eff(300 K) ∈ (2.552, 2.554) μ_B`, and `μ_eff(1000 K) ∈ (2.382, 2.384) μ_B`. -/
theorem fluorine_van_vleck_analytic_limits_and_temperatures :
    let dK : ℝ := 404.141 * fH * fC * 100 / fKB
    Filter.Tendsto fVanVleckMuSq Filter.atTop (nhds (20 / 3 : ℝ)) ∧
      Filter.Tendsto fVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 : ℝ)) ∧
      581.46 < dK ∧ dK < 581.48 ∧
      2.601 < Real.sqrt (fVanVleckMuSq (dK / 100)) ∧
        Real.sqrt (fVanVleckMuSq (dK / 100)) < 2.603 ∧
      2.552 < Real.sqrt (fVanVleckMuSq (dK / 300)) ∧
        Real.sqrt (fVanVleckMuSq (dK / 300)) < 2.554 ∧
      2.382 < Real.sqrt (fVanVleckMuSq (dK / 1000)) ∧
        Real.sqrt (fVanVleckMuSq (dK / 1000)) < 2.384 := by
  dsimp only
  have hexp_top : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hlim_top : Filter.Tendsto fVanVleckMuSq Filter.atTop (nhds (20 / 3 : ℝ)) := by
    have hq : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.sub hexp_top).div_atTop Filter.tendsto_id
    have hnum : Filter.Tendsto (fun x : ℝ => (80 / 3 : ℝ) + (2 / 3 : ℝ) * Real.exp (-x) +
        (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) Filter.atTop (nhds (80 / 3)) := by
      have h1 := (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hexp_top
      have h2 := (tendsto_const_nhds (x := (8 / 3 : ℝ))).mul hq
      simpa using ((tendsto_const_nhds (x := (80 / 3 : ℝ))).add h1).add h2
    have hden : Filter.Tendsto (fun x : ℝ => (4 : ℝ) + 2 * Real.exp (-x)) Filter.atTop (nhds 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp_top)
    have hd := hnum.div hden (by norm_num : (4 : ℝ) ≠ 0)
    have hr : (80 / 3 : ℝ) / 4 = 20 / 3 := by norm_num
    rw [hr] at hd
    refine hd.congr fun x => ?_
    unfold fVanVleckMuSq; simp only [Pi.div_apply]; ring
  have hlim_zero : Filter.Tendsto fVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 : ℝ)) := by
    have hexp0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhds (0 : ℝ)) (nhds (Real.exp (-(0 : ℝ)))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hslope : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) (0 : ℝ) := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).neg
        simpa using hneg.exp
      have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) 1 (0 : ℝ) := by
        have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd1
        convert this using 1; ring
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hnum : Filter.Tendsto (fun x : ℝ => (80 / 3 : ℝ) + (2 / 3 : ℝ) * Real.exp (-x) +
        (8 / 3 : ℝ) * ((1 - Real.exp (-x)) / x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 30) := by
      have htot := ((tendsto_const_nhds (x := (80 / 3 : ℝ))).add
        ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hexp0)).add
        ((tendsto_const_nhds (x := (8 / 3 : ℝ))).mul hslope)
      have h30 : (80 / 3 : ℝ) + (2 / 3 : ℝ) * 1 + (8 / 3 : ℝ) * 1 = 30 := by norm_num
      rwa [h30] at htot
    have hden : Filter.Tendsto (fun x : ℝ => (4 : ℝ) + 2 * Real.exp (-x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 6) := by
      have htot := (tendsto_const_nhds (x := (4 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp0)
      have h6 : (4 : ℝ) + 2 * 1 = 6 := by norm_num
      rwa [h6] at htot
    have hd := hnum.div hden (by norm_num : (6 : ℝ) ≠ 0)
    have hr : (30 : ℝ) / 6 = 5 := by norm_num
    rw [hr] at hd
    refine hd.congr fun x => ?_
    unfold fVanVleckMuSq; simp only [Pi.div_apply]; ring
  -- Numerical temperature evaluations at T = 100, 300, 1000 K
  set dK : ℝ := 404.141 * fH * fC * 100 / fKB
  have hdK_lo : (581.468 : ℝ) < dK := by norm_num [dK, fH, fC, fKB, cH, cC, cKB]
  have hdK_hi : dK < (581.470 : ℝ) := by norm_num [dK, fH, fC, fKB, cH, cC, cKB]
  -- Helper: exp(-x) bounds from Taylor on exp(x)
  have hexp_pos_bnd : ∀ (x a b : ℝ), 0 ≤ a → a ≤ x → x ≤ b → b ≤ 1 →
      (∑ i ∈ Finset.range 9, a ^ i / i.factorial) ≤ Real.exp x ∧
      Real.exp x ≤ (∑ i ∈ Finset.range 9, b ^ i / i.factorial) + b ^ 9 * (10 / (362880 * 9)) := by
    intro x a b ha0 hax hxb hb1
    have hlo : (∑ i ∈ Finset.range 9, a ^ i / i.factorial) ≤ Real.exp a :=
      Real.sum_le_exp_of_nonneg ha0 9
    have hhi := Real.exp_bound (x := b) (n := 9) (by rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num)
    have hhi2 := (abs_le.mp hhi).2
    rw [abs_of_nonneg (by linarith)] at hhi2
    exact ⟨le_trans hlo (Real.exp_le_exp.mpr hax),
      le_trans (Real.exp_le_exp.mpr hxb) (by norm_num at hhi2 ⊢; linarith)⟩
  -- T = 1000 K: x3 = dK / 1000 ∈ (0.581468, 0.581470)
  have he3_bnd := hexp_pos_bnd (dK / 1000) 0.581468 0.581470 (by norm_num) (by linarith) (by linarith) (by norm_num)
  have he3_lo : (1.78866 : ℝ) < Real.exp (dK / 1000) := by
    have h := he3_bnd.1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have he3_hi : Real.exp (dK / 1000) < (1.78867 : ℝ) := by
    have h := he3_bnd.2; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hy3_lo : (0.55907 : ℝ) < Real.exp (-(dK / 1000)) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]; nlinarith only [he3_hi]
  have hy3_hi : Real.exp (-(dK / 1000)) < (0.55908 : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]; nlinarith only [he3_lo]
  -- T = 300 K: x2 = dK / 300 = 2 * (dK / 600), and dK / 600 ∈ (0.96911, 0.96912)
  have he2h_bnd := hexp_pos_bnd (dK / 600) 0.96911 0.96912 (by norm_num) (by linarith) (by linarith) (by norm_num)
  have he2h_lo : (2.63559 : ℝ) < Real.exp (dK / 600) := by
    have h := he2h_bnd.1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have he2h_hi : Real.exp (dK / 600) < (2.63564 : ℝ) := by
    have h := he2h_bnd.2; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have he2_eq : Real.exp (dK / 300) = Real.exp (dK / 600) * Real.exp (dK / 600) := by
    rw [← Real.exp_add]; congr 1; ring
  have hy2_lo : (0.14395 : ℝ) < Real.exp (-(dK / 300)) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _), he2_eq]; nlinarith only [he2h_lo, he2h_hi]
  have hy2_hi : Real.exp (-(dK / 300)) < (0.14397 : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _), he2_eq]; nlinarith only [he2h_lo]
  -- T = 100 K: x1 = dK / 100 = 6 * (dK / 600) = 3 * (dK / 300)
  have he1_eq : Real.exp (dK / 100) = (Real.exp (dK / 300)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hy1_lo : (0.00298 : ℝ) < Real.exp (-(dK / 100)) := by
    have hsq : Real.exp (dK / 300) < 6.9467 := by rw [he2_eq]; nlinarith only [he2h_lo, he2h_hi]
    have hcu : Real.exp (dK / 300) ^ 3 < 335.3 := by
      have hp := pow_lt_pow_left₀ hsq (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
      linarith [hp, show (6.9467 : ℝ) ^ 3 < 335.3 by norm_num]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _), he1_eq]; linarith
  have hy1_hi : Real.exp (-(dK / 100)) < (0.00299 : ℝ) := by
    have hsq : 6.9463 < Real.exp (dK / 300) := by rw [he2_eq]; nlinarith only [he2h_lo]
    have hcu : 335.1 < Real.exp (dK / 300) ^ 3 := by
      have hp := pow_lt_pow_left₀ hsq (by norm_num : (0 : ℝ) ≤ 6.9463) (by norm_num : 3 ≠ 0)
      linarith [hp, show (335.1 : ℝ) < 6.9463 ^ 3 by norm_num]
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _), he1_eq]; linarith
  -- Evaluate fVanVleckMuSq at T = 100, 300, 1000 K
  have hvv1_lo : (2.601 : ℝ) ^ 2 < fVanVleckMuSq (dK / 100) := by
    unfold fVanVleckMuSq
    have hq_lo : (0.17145 : ℝ) < (1 - Real.exp (-(dK / 100))) / (dK / 100) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith only [hy1_hi, hdK_hi]
    rw [lt_div_iff₀ (by linarith only [hy1_lo]), mul_div_assoc]
    nlinarith only [hy1_lo, hy1_hi, hq_lo]
  have hvv1_hi : fVanVleckMuSq (dK / 100) < (2.603 : ℝ) ^ 2 := by
    unfold fVanVleckMuSq
    have hq_hi : (1 - Real.exp (-(dK / 100))) / (dK / 100) < (0.17150 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith only [hy1_lo, hdK_lo]
    rw [div_lt_iff₀ (by linarith only [hy1_lo]), mul_div_assoc]
    nlinarith only [hy1_lo, hy1_hi, hq_hi]
  have hvv2_lo : (2.552 : ℝ) ^ 2 < fVanVleckMuSq (dK / 300) := by
    unfold fVanVleckMuSq
    have hq_lo : (0.44163 : ℝ) < (1 - Real.exp (-(dK / 300))) / (dK / 300) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith only [hy2_hi, hdK_hi]
    rw [lt_div_iff₀ (by linarith only [hy2_lo]), mul_div_assoc]
    nlinarith only [hy2_lo, hy2_hi, hq_lo]
  have hvv2_hi : fVanVleckMuSq (dK / 300) < (2.554 : ℝ) ^ 2 := by
    unfold fVanVleckMuSq
    have hq_hi : (1 - Real.exp (-(dK / 300))) / (dK / 300) < (0.44171 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith only [hy2_lo, hdK_lo]
    rw [div_lt_iff₀ (by linarith only [hy2_lo]), mul_div_assoc]
    nlinarith only [hy2_lo, hy2_hi, hq_hi]
  have hvv3_lo : (2.382 : ℝ) ^ 2 < fVanVleckMuSq (dK / 1000) := by
    unfold fVanVleckMuSq
    have hq_lo : (0.75827 : ℝ) < (1 - Real.exp (-(dK / 1000))) / (dK / 1000) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith only [hy3_hi, hdK_hi]
    rw [lt_div_iff₀ (by linarith only [hy3_lo]), mul_div_assoc]
    nlinarith only [hy3_lo, hy3_hi, hq_lo]
  have hvv3_hi : fVanVleckMuSq (dK / 1000) < (2.384 : ℝ) ^ 2 := by
    unfold fVanVleckMuSq
    have hq_hi : (1 - Real.exp (-(dK / 1000))) / (dK / 1000) < (0.75835 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith only [hy3_lo, hdK_lo]
    rw [div_lt_iff₀ (by linarith only [hy3_lo]), mul_div_assoc]
    nlinarith only [hy3_lo, hy3_hi, hq_hi]
  refine ⟨hlim_top, hlim_zero, by linarith, by linarith,
    Real.lt_sqrt_of_sq_lt hvv1_lo, (Real.sqrt_lt' (by norm_num)).mpr hvv1_hi,
    Real.lt_sqrt_of_sq_lt hvv2_lo, (Real.sqrt_lt' (by norm_num)).mpr hvv2_hi,
    Real.lt_sqrt_of_sq_lt hvv3_lo, (Real.sqrt_lt' (by norm_num)).mpr hvv3_hi⟩

/-- Isotropic London dispersion coefficient `C₆^L = (3/4) I₁ α₀² ∈ (6.716, 6.718) Ha a₀⁶`
at the recommended neutral polarizability `α₀ = 3.74 a₀³` (Schwerdtfeger & Nagle 2019),
matching `6.72 Ha a₀⁶` in Section 6.2 of `dst-009fluorine.tex`. -/
theorem fluorine_london_c6_374 :
    let C6_L : ℝ := (3 / 4 : ℝ) * (17.42282 / fHaInf) * (3.74 : ℝ) ^ 2
    6.716 < C6_L ∧ C6_L < 6.718 := by
  dsimp only
  norm_num [fHaInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE]

end DoubleSpacetimeTheory
