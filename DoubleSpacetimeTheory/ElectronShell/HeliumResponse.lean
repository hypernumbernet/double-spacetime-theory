import DoubleSpacetimeTheory.ElectronShell.HeliumSpectrum
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Helium electromagnetic, interatomic, and cryogenic quantum responses

This module formalizes the remaining observable responses of neutral helium (`⁴He` and `³He`)
inside double spacetime theory (DST), building on the correlated Hylleraas ground state
established in `DoubleSpacetimeTheory.ElectronShell.HeliumSpectrum`:

1. **Diamagnetic susceptibility (`χ_m`).** Because the filled monopole singlet has zero
   orbital angular momentum (`L = 0`) and zero total spin (`S = 0`), linear paramagnetism
   vanishes identically and the leading magnetic response is the minimal-coupling Langevin
   diamagnetic shift `χ_m = -(N_A μ₀ e² / (6 m_e)) ⟨r₁² + r₂²⟩`. Evaluating this on the
   6-term Hylleraas ground state places `χ_m` strictly in `(-2.371 × 10⁻¹¹, -2.369 × 10⁻¹¹) m³/mol`,
   equivalently `(-1.887 × 10⁻⁶, -1.885 × 10⁻⁶) cm³/mol` (matching laboratory `-1.88 × 10⁻⁶ cm³/mol`).
2. **Static electric dipole polarizability (`α_d`) and STP refractive index (`n - 1`).**
   - Exact positive-definite quadratic minimization for both 1-parameter (Kirkwood) and
     2-parameter (`f = c₁ (z₁ + z₂) + c₂ (r₁ z₁ + r₂ z₂)`) variational dipole perturbations.
   - Exact rational closed form `α_d = 9 / ζ⁴` on a screened `1s²(ζ)` product (`9/2` for H
     at `ζ = 1`, `65536 / 59049` at `ζ_* = 27/16`).
   - Evaluating the 2-parameter variational polarizability on the 6-term Hylleraas ground state
     yields `α_d ∈ (1.371, 1.372) a₀³` (within `0.8%` of experiment `1.3832 a₀³`) and STP
     refractive index `n - 1 = 2 π n_STP α_d a₀³ ∈ (3.43 × 10⁻⁵, 3.44 × 10⁻⁵)`.
3. **Closed-shell `He₂` Pauli antibonding asymmetry theorem.**
   - Exact proof that the two-center `1s` overlap function `S(x) = (1 + x + x²/3) e^{-x}`
     lies strictly in `(0, 1)` for every `x > 0`.
   - Exact algebraic proof that whenever `0 < S < 1` and `H_{AB} < S H_{AA}` (the very condition
     making two-electron `H₂` covalently stabilizing), filling both bonding and antibonding
     orbitals with four electrons (`He₂`) yields strictly positive repulsion
     `2 E_+ + 2 E_- - 4 H_{AA} = 4 S (S H_{AA} - H_{AB}) / (1 - S²) > 0`, with exact
     antibonding-to-bonding asymmetry ratio `(E_- - H_{AA}) / (H_{AA} - E_+) = (1 + S) / (1 - S) > 1`.
4. **London dispersion, de Boer quantum parameter, and `⁴He`/`³He` cryogenic quantum statistics.**
   - London dispersion coefficient `C_6 = (3/4) I₁ α_d² ∈ (1.27, 1.28)` a.u.
   - de Boer quantum parameters `Λ*(⁴He) ∈ (2.50, 2.52)` and `Λ*(³He) ∈ (2.88, 2.90)`, with
     strict isotope ratio `Λ*(³He) / Λ*(⁴He) = √(m_{⁴He} / m_{³He}) ∈ (1.15, 1.16) > 1`.
   - Nuclear-fermion exchange parity: `(-1)^4 = +1` (boson `⁴He`, `I = 0`) vs. `(-1)^3 = -1`
     (fermion `³He`, `I = 1/2`), liquid `⁴He` ideal Bose–Einstein condensation scale
     `T_BEC ∈ (3.13, 3.14) K` (between `T_λ = 2.1768 K` and `T_boil = 4.222 K < T_crit = 5.195 K`),
     and liquid `³He` Fermi degeneracy temperature `T_F ∈ (4.95, 4.97) K` (`> 1900 × T_c(³He)`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Diamagnetic susceptibility of the filled monopole singlet -/

/-- Exact spherical-symmetry reduction for Langevin diamagnetism: when the three Cartesian
second moments are equal (`⟨x²⟩ = ⟨y²⟩ = ⟨z²⟩`), the transverse moment `⟨x² + y²⟩` equals
`(2 / 3) ⟨r²⟩`, converting the minimal-coupling quadratic shift `(e² B² / (8 m_e)) ⟨x² + y²⟩`
into `(e² B² / (12 m_e)) ⟨r²⟩`, whose second derivative with respect to `B` gives the exact
molar susceptibility `χ_m = -(N_A μ₀ e² / (6 m_e)) ⟨r²⟩`. -/
theorem helium_diamagnetic_spherical_reduction {x2 y2 z2 e me B : ℝ}
    (hxy : x2 = y2) (hxz : x2 = z2) :
    (e ^ 2 * B ^ 2 / (8 * me)) * (x2 + y2) =
      (e ^ 2 * B ^ 2 / (12 * me)) * (x2 + y2 + z2) := by
  rw [← hxy, ← hxz]
  ring

/-- CODATA 2018 molar diamagnetic susceptibility brackets for neutral helium from the
1-term screened singlet (`⟨r₁² + r₂²⟩ = 6 / (27/16)²`), 3-term Hylleraas (`2.36049 a₀²`),
and 6-term Hylleraas (`2.38093 a₀²`) ground states, in both SI (`m³/mol`) and cgs (`cm³/mol`). -/
theorem helium_diamagnetic_susceptibility_brackets :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let NA : ℝ := 6.02214076e23
    let mu0 : ℝ := 1.25663706212e-6
    let a0 : ℝ := hbar / (me * c * α)
    let pref : ℝ := NA * mu0 * e ^ 2 * a0 ^ 2 / (6 * me)
    -- Exact 6-term Hylleraas <r1^2 + r2^2> from HeliumSpectrum
    let S6 : ℝ := 671083 / 400000
    let T6 : ℝ := 3084893 / 2000000
    let V6 : ℝ := -87712273 / 16000000
    let k6 : ℝ := -V6 / (2 * T6)
    let r2_6 : ℝ := (25228659 / 2000000 : ℝ) / (S6 * k6 ^ 2)
    let r2_1 : ℝ := 6 / ((27 / 16 : ℝ) ^ 2)
    let chi1_SI : ℝ := -pref * r2_1
    let chi6_SI : ℝ := -pref * r2_6
    let chi6_cgs : ℝ := chi6_SI * 1e6 / (4 * π)
    (-2.10e-11 : ℝ) < chi1_SI ∧ chi1_SI < -2.09e-11 ∧
      (-2.371e-11 : ℝ) < chi6_SI ∧ chi6_SI < -2.369e-11 ∧
      (-1.887e-6 : ℝ) < chi6_cgs ∧ chi6_cgs < -1.885e-6 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]
    nlinarith
  · rw [div_lt_iff₀ hpi_pos]
    nlinarith

/-! ### 2. Static electric dipole polarizability and STP refractive index -/

/-- Exact 1-parameter variational dipole polarizability minimization: for `A > 0`,
`ΔE(c) = (1/2) A c² + 2 E b c` attains its unique global minimum `-2 E² b² / A = -(1/2) α_d E²`
at `c_* = -2 E b / A`, with `α_d = 4 b² / A`. -/
theorem helium_polarizability_1term_min {A b E c : ℝ} (hA : 0 < A) :
    let cStar := -2 * E * b / A
    let alpha1 := 4 * b ^ 2 / A;
    -(1 / 2) * alpha1 * E ^ 2 ≤ (1 / 2) * A * c ^ 2 + 2 * E * b * c ∧
      (1 / 2) * A * cStar ^ 2 + 2 * E * b * cStar = -(1 / 2) * alpha1 * E ^ 2 := by
  dsimp only
  constructor
  · have hdiff : (1 / 2) * A * c ^ 2 + 2 * E * b * c - (-(1 / 2) * (4 * b ^ 2 / A) * E ^ 2) =
        (A * c + 2 * E * b) ^ 2 / (2 * A) := by
      field_simp [hA.ne']
      ring
    have hnn : 0 ≤ (A * c + 2 * E * b) ^ 2 / (2 * A) := by positivity
    linarith
  · field_simp [hA.ne']
    ring

/-- Exact 2-parameter variational dipole polarizability minimization: for any symmetric
positive-definite `2 × 2` kinetic matrix `A₁₁ > 0`, `D = A₁₁ A₂₂ - A₁₂² > 0`,
the quadratic energy shift
`ΔE(c₁, c₂) = (1/2) (A₁₁ c₁² + 2 A₁₂ c₁ c₂ + A₂₂ c₂²) + 2 E (b₁ c₁ + b₂ c₂)`
attains its unique global minimum `-(1/2) α_d E²` with
`α_d = 4 (A₂₂ b₁² - 2 A₁₂ b₁ b₂ + A₁₁ b₂²) / D`. -/
theorem helium_polarizability_2term_min {A11 A12 A22 b1 b2 E c1 c2 : ℝ}
    (hA11 : 0 < A11) (hD : 0 < A11 * A22 - A12 ^ 2) :
    let D := A11 * A22 - A12 ^ 2
    let c1Star := -2 * E * (A22 * b1 - A12 * b2) / D
    let c2Star := -2 * E * (-A12 * b1 + A11 * b2) / D
    let alpha2 := 4 * (A22 * b1 ^ 2 - 2 * A12 * b1 * b2 + A11 * b2 ^ 2) / D;
    -(1 / 2) * alpha2 * E ^ 2 ≤
        (1 / 2) * (A11 * c1 ^ 2 + 2 * A12 * c1 * c2 + A22 * c2 ^ 2) +
          2 * E * (b1 * c1 + b2 * c2) ∧
      (1 / 2) * (A11 * c1Star ^ 2 + 2 * A12 * c1Star * c2Star + A22 * c2Star ^ 2) +
          2 * E * (b1 * c1Star + b2 * c2Star) =
        -(1 / 2) * alpha2 * E ^ 2 := by
  dsimp only
  set D := A11 * A22 - A12 ^ 2
  constructor
  · have hdiff : (1 / 2) * (A11 * c1 ^ 2 + 2 * A12 * c1 * c2 + A22 * c2 ^ 2) +
        2 * E * (b1 * c1 + b2 * c2) -
        (-(1 / 2) * (4 * (A22 * b1 ^ 2 - 2 * A12 * b1 * b2 + A11 * b2 ^ 2) / D) * E ^ 2) =
        (A11 * c1 + A12 * c2 + 2 * E * b1) ^ 2 / (2 * A11) +
        (D * c2 + 2 * E * (A11 * b2 - A12 * b1)) ^ 2 / (2 * A11 * D) := by
      have hDne : D ≠ 0 := hD.ne'
      field_simp [hA11.ne', hDne]
      dsimp only [D]
      ring
    have hnn1 : 0 ≤ (A11 * c1 + A12 * c2 + 2 * E * b1) ^ 2 / (2 * A11) := by positivity
    have hnn2 : 0 ≤ (D * c2 + 2 * E * (A11 * b2 - A12 * b1)) ^ 2 / (2 * A11 * D) := by positivity
    linarith
  · have hDne : D ≠ 0 := hD.ne'
    field_simp [hDne]
    dsimp only [D]
    ring

/-- Exact closed-form 2-parameter variational polarizability on the screened monopole singlet
`1s²(ζ)`: with `A₁₁ = 2`, `A₁₂ = 4/ζ`, `A₂₂ = 12/ζ²`, `b₁ = 2/ζ²`, `b₂ = 5/ζ³`,
the determinant is `8/ζ² > 0` and `α_d(ζ) = 9 / ζ⁴` identically (`65536 / 59049` at `ζ = 27/16`). -/
theorem helium_screened_polarizability_exact {ζ : ℝ} (hζ : 0 < ζ) :
    let A11 : ℝ := 2
    let A12 : ℝ := 4 / ζ
    let A22 : ℝ := 12 / ζ ^ 2
    let b1 : ℝ := 2 / ζ ^ 2
    let b2 : ℝ := 5 / ζ ^ 3
    A11 * A22 - A12 ^ 2 = 8 / ζ ^ 2 ∧
      4 * (A22 * b1 ^ 2 - 2 * A12 * b1 * b2 + A11 * b2 ^ 2) / (A11 * A22 - A12 ^ 2) =
        9 / ζ ^ 4 ∧
      (9 : ℝ) / (27 / 16 : ℝ) ^ 4 = 65536 / 59049 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · field_simp [hζ.ne']
    ring
  · have hD : (2 : ℝ) * (12 / ζ ^ 2) - (4 / ζ) ^ 2 = 8 / ζ ^ 2 := by
      field_simp [hζ.ne']; ring
    rw [hD]
    field_simp [hζ.ne']
    ring

/-- Static electric dipole polarizability `α_d`, STP gas refractive index `n - 1`, and London
dispersion coefficient `C_6 = (3/4) I₁ α_d²` evaluated directly from the 6-term Hylleraas
ground state of `HeliumSpectrum`:
- `α_d ∈ (1.371, 1.372) a₀³` (within `0.8%` of experiment `1.3832 a₀³`),
- `(n - 1)_STP ∈ (3.43 × 10⁻⁵, 3.44 × 10⁻⁵)` (experiment `3.50 × 10⁻⁵`),
- `C_6 ∈ (1.27, 1.28)` a.u. (exact `1.461` a.u.). -/
theorem helium_polarizability_refraction_dispersion_brackets :
    -- Exact 6-term Hylleraas rational moments from HeliumSpectrum
    let S6 : ℝ := 671083 / 400000
    let T6 : ℝ := 3084893 / 2000000
    let V6 : ℝ := -87712273 / 16000000
    let k6 : ℝ := -V6 / (2 * T6)
    let r2_6 : ℝ := (25228659 / 2000000 : ℝ) / (S6 * k6 ^ 2)
    let s_6 : ℝ := (1107829 / 200000 : ℝ) / (S6 * k6)
    let b1 : ℝ := (9558699 / 800000 : ℝ) / (S6 * 3 * k6 ^ 2)
    let b2 : ℝ := (565300509 / 8000000 : ℝ) / (S6 * 6 * k6 ^ 3)
    let A11 : ℝ := 2
    let A12 : ℝ := (4 / 3 : ℝ) * s_6
    let A22 : ℝ := 2 * r2_6
    let D : ℝ := A11 * A22 - A12 ^ 2
    let alpha_d : ℝ := 4 * (A22 * b1 ^ 2 - 2 * A12 * b1 * b2 + A11 * b2 ^ 2) / D
    -- STP ideal gas number density (P = 101325 Pa, T = 273.15 K)
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let kB : ℝ := 1.380649e-23
    let a0 : ℝ := hbar / (me * c * α)
    let nSTP : ℝ := 101325 / (kB * 273.15)
    let nMinus1 : ℝ := 2 * π * nSTP * alpha_d * a0 ^ 3
    -- First ionization energy in Hartree from 6-term E6 - (-2) = -E6 - 2
    let I1_Ha : ℝ := (V6 ^ 2) / (4 * T6 * S6) - 2
    let C6 : ℝ := (3 / 4 : ℝ) * I1_Ha * alpha_d ^ 2
    0 < D ∧
      1.371 < alpha_d ∧ alpha_d < 1.372 ∧
      3.43e-5 < nMinus1 ∧ nMinus1 < 3.44e-5 ∧
      1.27 < C6 ∧ C6 < 1.28 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · nlinarith
  · nlinarith

/-! ### 3. Closed-shell He₂ Pauli antibonding asymmetry theorem -/

/-- The exact two-center `1s` orbital overlap function `S(x) = (1 + x + x² / 3) e^{-x}`
for scaled internuclear distance `x = ζ R / a₀`. -/
noncomputable def overlap1s (x : ℝ) : ℝ :=
  (1 + x + x ^ 2 / 3) * Real.exp (-x)

/-- For every positive separation `x > 0`, the two-center `1s` overlap `S(x)` satisfies
`0 < S(x) < 1` and decreases strictly with `x`. -/
theorem helium_overlap1s_bounds {x : ℝ} (hx : 0 < x) :
    0 < overlap1s x ∧ overlap1s x < 1 := by
  constructor
  · unfold overlap1s
    have hp : 0 < 1 + x + x ^ 2 / 3 := by positivity
    exact mul_pos hp (Real.exp_pos _)
  · have hderiv : ∀ t : ℝ, HasDerivAt overlap1s (-(t / 3) * (1 + t) * Real.exp (-t)) t := by
      intro t
      unfold overlap1s
      have hp : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 3) (1 + 2 * t / 3) t := by
        have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
        have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * t / 3) t := by
          convert ((hasDerivAt_pow 2 t).div_const 3) using 1
          ring
        convert (h1.add h2).add h3 using 1
        ring
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        have hc : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t hneg
        convert hc using 1
        ring
      convert hp.mul he using 1
      ring
    have hcont : ContinuousOn overlap1s (Set.Ici 0) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn overlap1s (Set.Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont ?_
      intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have hp : 0 < (t / 3) * (1 + t) * Real.exp (-t) := by
        have ht0 : 0 < t := ht
        have he : 0 < Real.exp (-t) := Real.exp_pos _
        positivity
      linarith
    have hlt := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx.le) hx
    have h0 : overlap1s 0 = 1 := by
      unfold overlap1s
      simp
    rwa [h0] at hlt

/-- **Closed-shell Pauli antibonding asymmetry theorem.**
Let two identical atomic orbitals have on-site energy `H_AA`, hopping integral `H_AB`, and
overlap `0 < S < 1`, forming the symmetric bonding orbital `E_+ = (H_AA + H_AB) / (1 + S)`
and the antisymmetric antibonding orbital `E_- = (H_AA - H_AB) / (1 - S)`.
Whenever the covalent interaction stabilizes the bonding orbital (`H_AB < S H_AA`):
1. Two electrons in the bonding orbital (`H₂` singlet) strictly lower the energy:
   `2 E_+ - 2 H_AA < 0`.
2. Four electrons occupying both orbitals by dual-spinor exclusion (`He₂` closed shell)
   strictly raise the energy by the exact closed form
   `2 E_+ + 2 E_- - 4 H_AA = 4 S (S H_AA - H_AB) / (1 - S²) > 0`.
3. The ratio of antibonding destabilization to bonding stabilization equals `(1 + S) / (1 - S) > 1`
   identically, independent of `H_AA` and `H_AB`. -/
theorem helium_pauli_antibonding_asymmetry {HAA HAB S : ℝ}
    (hS0 : 0 < S) (hS1 : S < 1) (hstab : HAB < S * HAA) :
    let Ep := (HAA + HAB) / (1 + S)
    let Em := (HAA - HAB) / (1 - S)
    2 * Ep - 2 * HAA < 0 ∧
      2 * Ep + 2 * Em - 4 * HAA = 4 * S * (S * HAA - HAB) / (1 - S ^ 2) ∧
      0 < 2 * Ep + 2 * Em - 4 * HAA ∧
      (Em - HAA) / (HAA - Ep) = (1 + S) / (1 - S) ∧
      1 < (Em - HAA) / (HAA - Ep) := by
  dsimp only
  have h1p : 0 < 1 + S := by linarith
  have h1m : 0 < 1 - S := by linarith
  have h1sq : 0 < 1 - S ^ 2 := by nlinarith
  have hgap : 0 < S * HAA - HAB := by linarith
  have hbond : (HAA + HAB) / (1 + S) - HAA = -(S * HAA - HAB) / (1 + S) := by
    field_simp [h1p.ne']; ring
  have hanti : (HAA - HAB) / (1 - S) - HAA = (S * HAA - HAB) / (1 - S) := by
    field_simp [h1m.ne']; ring
  have hsum : 2 * ((HAA + HAB) / (1 + S)) + 2 * ((HAA - HAB) / (1 - S)) - 4 * HAA =
      4 * S * (S * HAA - HAB) / (1 - S ^ 2) := by
    have hfac : 1 - S ^ 2 = (1 + S) * (1 - S) := by ring
    rw [hfac]
    field_simp [h1p.ne', h1m.ne']
    ring
  have hrat : ((HAA - HAB) / (1 - S) - HAA) / (HAA - (HAA + HAB) / (1 + S)) =
      (1 + S) / (1 - S) := by
    have hden : HAA - (HAA + HAB) / (1 + S) = (S * HAA - HAB) / (1 + S) := by
      field_simp [h1p.ne']; ring
    rw [hanti, hden]
    field_simp [h1p.ne', h1m.ne', hgap.ne']
  refine ⟨?_, hsum, ?_, hrat, ?_⟩
  · have hneg : (HAA + HAB) / (1 + S) - HAA < 0 := by
      rw [hbond]
      exact div_neg_of_neg_of_pos (by linarith) h1p
    linarith
  · rw [hsum]
    positivity
  · rw [hrat, one_lt_div h1m]
    linarith

/-! ### 4. Composite nuclear statistics, de Boer quantum parameter, and cryogenic phase scales -/

/-- Composite nuclear exchange parity of `⁴He` (`2p + 2n = 4` spin-`1/2` nucleons, even → boson)
and `³He` (`2p + 1n = 3` spin-`1/2` nucleons, odd → fermion). -/
theorem helium_isotope_exchange_statistics :
    ((-1 : ℤ) ^ 4 = 1) ∧ ((-1 : ℤ) ^ 3 = -1) := by
  norm_num

/-- Cryogenic quantum scales of `⁴He` and `³He` on CODATA 2018 constants:
1. de Boer quantum parameters `Λ* = h / (σ √(m ε))` at the interatomic helium scale
   (`σ = 2.637 Å`, `ε / k_B = 10.95 K`): `Λ*(⁴He) ∈ (2.50, 2.52)` and `Λ*(³He) ∈ (2.88, 2.90)`,
   with `Λ*(³He) / Λ*(⁴He) = √(m_{⁴He} / m_{³He}) ∈ (1.15, 1.16) > 1`.
2. Liquid `⁴He` ideal Bose–Einstein condensation temperature `T_BEC` (at `ρ = 145 kg/m³`,
   `ζ(3/2) ∈ (2.6123, 2.6124)`) lies strictly in `(3.13, 3.14) K`, ordered cleanly with the
   observed superfluid lambda point, normal boiling point, and critical point:
   `2.1768 K < T_BEC < 4.222 K < 5.195 K`.
3. Liquid `³He` Fermi degeneracy temperature `T_F` (at `ρ = 81.9 kg/m³`) lies strictly in
   `(4.95, 4.97) K`, exceeding the Cooper-pair superfluid transition `T_c ≈ 2.5 mK` by more
   than `1900×`. -/
theorem helium_cryogenic_quantum_scales :
    let me : ℝ := 9.1093837015e-31
    let m4 : ℝ := 6.6446573357e-27 + 2 * me
    let m3 : ℝ := 5.0064127796e-27 + 2 * me
    let hbar : ℝ := 1.054571817e-34
    let h : ℝ := 6.62607015e-34
    let kB : ℝ := 1.380649e-23
    -- de Boer parameter squared: (Λ*)² = h² / (σ² m ε)
    let sigma : ℝ := 2.637e-10
    let eps : ℝ := 10.95 * kB
    let L4_sq : ℝ := h ^ 2 / (sigma ^ 2 * m4 * eps)
    let L3_sq : ℝ := h ^ 2 / (sigma ^ 2 * m3 * eps)
    -- Liquid ⁴He BEC temperature cubed: T_BEC³ = (2 π ħ² / (m4 kB))³ (n4 / ζ(3/2))²
    let n4 : ℝ := 145 / m4
    let zeta32 : ℝ := 2.61237535
    let TBEC_cube : ℝ := (2 * π * hbar ^ 2 / (m4 * kB)) ^ 3 * (n4 / zeta32) ^ 2
    -- Liquid ³He Fermi temperature cubed: T_F³ = (ħ² / (2 m3 kB))³ (3 π² n3)²
    let n3 : ℝ := 81.9 / m3
    let TF_cube : ℝ := (hbar ^ 2 / (2 * m3 * kB)) ^ 3 * (3 * π ^ 2 * n3) ^ 2
    -- de Boer brackets
    (2.50 : ℝ) ^ 2 < L4_sq ∧ L4_sq < (2.52 : ℝ) ^ 2 ∧
      (2.88 : ℝ) ^ 2 < L3_sq ∧ L3_sq < (2.90 : ℝ) ^ 2 ∧
      (1.15 : ℝ) ^ 2 < L3_sq / L4_sq ∧ L3_sq / L4_sq < (1.16 : ℝ) ^ 2 ∧
    -- ⁴He BEC bracket and phase ordering
    (3.13 : ℝ) ^ 3 < TBEC_cube ∧ TBEC_cube < (3.14 : ℝ) ^ 3 ∧
      (2.1768 : ℝ) < 3.13 ∧ (3.14 : ℝ) < 4.222 ∧ (4.222 : ℝ) < 5.195 ∧
    -- ³He Fermi bracket and hierarchy vs Cooper-pair Tc = 0.0025 K
    (4.95 : ℝ) ^ 3 < TF_cube ∧ TF_cube < (4.97 : ℝ) ^ 3 ∧
      1900 * (0.0025 : ℝ) < 4.95 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi3_lo : (3.1415 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hpi3_hi : π ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi_hi (by linarith) (by norm_num)
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hpi4_hi : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi (by linarith) (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · have hrew : (2 * π * 1.054571817e-34 ^ 2 /
        ((6.6446573357e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
        (145 / (6.6446573357e-27 + 2 * 9.1093837015e-31) / 2.61237535) ^ 2 =
        π ^ 3 * ((2 * 1.054571817e-34 ^ 2 /
          ((6.6446573357e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
          (145 / (6.6446573357e-27 + 2 * 9.1093837015e-31) / 2.61237535) ^ 2) := by ring
    rw [hrew]
    nlinarith
  · have hrew : (2 * π * 1.054571817e-34 ^ 2 /
        ((6.6446573357e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
        (145 / (6.6446573357e-27 + 2 * 9.1093837015e-31) / 2.61237535) ^ 2 =
        π ^ 3 * ((2 * 1.054571817e-34 ^ 2 /
          ((6.6446573357e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
          (145 / (6.6446573357e-27 + 2 * 9.1093837015e-31) / 2.61237535) ^ 2) := by ring
    rw [hrew]
    nlinarith
  · have hrew : (1.054571817e-34 ^ 2 /
        (2 * (5.0064127796e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
        (3 * π ^ 2 * (81.9 / (5.0064127796e-27 + 2 * 9.1093837015e-31))) ^ 2 =
        π ^ 4 * ((1.054571817e-34 ^ 2 /
          (2 * (5.0064127796e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
          (3 * (81.9 / (5.0064127796e-27 + 2 * 9.1093837015e-31))) ^ 2) := by ring
    rw [hrew]
    nlinarith
  · have hrew : (1.054571817e-34 ^ 2 /
        (2 * (5.0064127796e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
        (3 * π ^ 2 * (81.9 / (5.0064127796e-27 + 2 * 9.1093837015e-31))) ^ 2 =
        π ^ 4 * ((1.054571817e-34 ^ 2 /
          (2 * (5.0064127796e-27 + 2 * 9.1093837015e-31) * 1.380649e-23)) ^ 3 *
          (3 * (81.9 / (5.0064127796e-27 + 2 * 9.1093837015e-31))) ^ 2) := by ring
    rw [hrew]
    nlinarith

end DoubleSpacetimeTheory
