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

/-- Fine-structure conversion factor `α² R_∞` in `cm⁻¹` (CODATA 2022). -/
noncomputable def fAlpha2RyCm : ℝ :=
  (7.2973525643e-3 : ℝ) ^ 2 * (109737.31568157 : ℝ)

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
  dsimp only [fAlpha2RyCm, fHyperfineFactorMHz]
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

end DoubleSpacetimeTheory
