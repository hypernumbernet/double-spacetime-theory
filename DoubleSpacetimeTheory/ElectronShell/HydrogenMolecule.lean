import DoubleSpacetimeTheory.ElectronShell.Helium
import DoubleSpacetimeTheory.ElectronShell.VibrationsAndThermal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The hydrogen molecule and the laboratory phase changes

This module records the facts used by the molecule section of
`papers/atoms/dst-hydrogen.tex`.

1. **Two protons.** The reduced mass of two equal proton masses is half of
   one proton mass. A mode of curvature `K` and inertia `m`, with the
   Compton relation `ℏ = m_e c ℓ` rather than `ℏ = m c ℓ`, has formal
   quantum `ℏ ω = m_e c² √(K α m_e / m)`.
2. **Para and ortho.** The singlet is antisymmetric and each triplet matrix
   is symmetric. A spin-independent amplitude between the singlet and any
   symmetric nuclear-spin matrix vanishes. Exchange of the two nuclei
   multiplies a rotor level `J` by `(-1)^J`. When the product of that sign
   and the nuclear-spin exchange sign is `-1`, even `J` admits only the
   antisymmetric sign and odd `J` admits only the symmetric sign. The ground
   level `J = 0` admits only the antisymmetric sign.
3. **Rotor ladder.** The rigid-rotor energy `B J (J + 1)` places `J = 1` at
   `2B`, `J = 2` at `6B = 3 · (2B)`, and `J = 3` at `12B = 6 · (2B)`.
4. **Handbook scales.** At the CODATA 2018 and exact SI values, `k_B T` at
   the parahydrogen triple point, normal boiling point, and critical point,
   the leading vibrational interval, the first rotational gap, and the
   boiling-point enthalpy of vaporization per molecule stand in a strict
   order. The same gap exceeds `8 k_B T` at the boiling point and `5 k_B T`
   at the critical point. The para-to-ortho triple-point shift, read as
   `k_B ΔT`, is smaller than the rotational gap by a factor greater than
   `800`.
5. **Equilibrium weight.** `exp 1 > 27/10`, so `exp 8 > 2700` and
   `exp 5 > 140`. The nuclear-rotational weight `9` of `J = 1`, times the
   Boltzmann factor of a gap larger than `8 k_B T` or `5 k_B T`, is therefore
   strictly smaller than `1/300` or `1/15`.
6. **Covalent square.** Inside the parent curvature window the proton-diagonal
   quantum exceeds `184 eV` and the electron quantum exceeds `8500 eV`. At
   the critical temperature the dimensionless ratio of a quantum above
   `184 eV` to `k_B T` exceeds `64000`.
7. **Two lengths.** The handbook internuclear distance `0.74144 Å` exceeds a
   point-lump square side read between `1.207 ℓ_E` and `1.209 ℓ_E` by a factor
   strictly between `158.8` and `159.1`. That factor is not removed by
   rescaling `ℓ_E`: the side is an electron--proton length of the point-lump
   equilibrium, and the handbook distance is the spectroscopic proton--proton
   length.
-/

open Real Finset Matrix

namespace DoubleSpacetimeTheory

/-! ### Inertia and the formal quantum -/

/-- The reduced mass of two equal masses is half of either mass. -/
theorem hydrogen_two_proton_reduced_mass {mp : ℝ} (hmp : mp ≠ 0) :
    mp * mp / (mp + mp) = mp / 2 := by
  field_simp [hmp]
  ring

/-- Formal quantum of a restoring mode whose inertia `m` need not be the mass
in the Compton relation `ℏ = m_e c ℓ`. Under `ω² = K k e² / (m ℓ³)`,
`k e² = α ℏ c`, and `ℏ = m_e c ℓ`,
`ℏ ω = m_e c² √(K α m_e / m)`. -/
theorem hydrogen_molecule_mode_quantum {K α m me c ℓ ℏ ke2 ω : ℝ}
    (hω : ω ^ 2 = K * ke2 / (m * ℓ ^ 3))
    (hke : ke2 = α * ℏ * c)
    (hℏ : ℏ = me * c * ℓ)
    (hm : 0 < m) (hme : 0 < me) (hc : 0 < c) (hℓ : 0 < ℓ) (hω0 : 0 ≤ ω)
    (hKα : 0 ≤ K * α * me / m) :
    ℏ * ω = me * c ^ 2 * √(K * α * me / m) := by
  have hsq : (ℏ * ω) ^ 2 = (me * c ^ 2 * √(K * α * me / m)) ^ 2 := by
    calc (ℏ * ω) ^ 2
        = ℏ ^ 2 * ω ^ 2 := by ring
      _ = ℏ ^ 2 * (K * ke2 / (m * ℓ ^ 3)) := by rw [hω]
      _ = ℏ ^ 2 * (K * (α * ℏ * c) / (m * ℓ ^ 3)) := by rw [hke]
      _ = (me * c * ℓ) ^ 2 * (K * (α * (me * c * ℓ) * c) / (m * ℓ ^ 3)) := by rw [hℏ]
      _ = (me * c ^ 2) ^ 2 * (K * α * me / m) := by
        field_simp [hm.ne', hme.ne', hℓ.ne']
      _ = (me * c ^ 2) ^ 2 * (√(K * α * me / m)) ^ 2 := by rw [sq_sqrt hKα]
      _ = (me * c ^ 2 * √(K * α * me / m)) ^ 2 := by ring
  have hnn : 0 ≤ me * c ^ 2 * √(K * α * me / m) := by positivity
  have hleft : 0 ≤ ℏ * ω := by
    have hℏpos : 0 < ℏ := by rw [hℏ]; positivity
    exact mul_nonneg hℏpos.le hω0
  exact (sq_eq_sq₀ hleft hnn).mp hsq

/-! ### Nuclear singlet, nuclear triplet, and the rotor -/

/-- The proton singlet is antisymmetric, and each proton triplet matrix is
symmetric. The same matrices are the electron singlet and the electron triplet. -/
theorem hydrogen_proton_exchange_signs :
    singletᵀ = -singlet ∧
      tripletUpᵀ = tripletUp ∧ tripletSymᵀ = tripletSym ∧ tripletDownᵀ = tripletDown :=
  helium_exchange_symmetry

/-- A spin-independent amplitude between the nuclear singlet and any symmetric
nuclear-spin matrix vanishes. Parahydrogen is the singlet and orthohydrogen
is the triplet, so this amplitude does not convert one into the other. -/
theorem hydrogen_para_ortho_amplitude (Ψ : TwoSpinor) (c : ℂ) (hΨ : Ψᵀ = Ψ) :
    spinOverlap singlet Ψ = 0 ∧ spinOverlap (c • singlet) Ψ = 0 :=
  helium_dipole_selection Ψ c hΨ

private lemma hydrogen_neg_one_pow_even (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih]
    norm_num

private lemma hydrogen_neg_one_pow_odd (k : ℕ) : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, hydrogen_neg_one_pow_even]
  norm_num

/-- Even `J` is symmetric under nuclear exchange and odd `J` is antisymmetric,
when the exchange sign of level `J` is `(-1)^J`. Two fermions with a symmetric
electronic factor require the product of the nuclear-spin sign and this rotor
sign to equal `-1`. Even `J` then admits only the antisymmetric nuclear sign,
and odd `J` admits only the symmetric nuclear sign. -/
theorem hydrogen_molecule_rotor_spin_selection (J : ℕ) (spinSign : ℤ)
    (hspin : spinSign = 1 ∨ spinSign = -1)
    (hferm : spinSign * ((-1 : ℤ) ^ J) = -1) :
    (Even J → spinSign = -1) ∧ (Odd J → spinSign = 1) := by
  constructor
  · intro hJ
    obtain ⟨k, hk⟩ := hJ
    rw [hk] at hferm
    rw [show k + k = 2 * k by omega] at hferm
    rw [hydrogen_neg_one_pow_even] at hferm
    rcases hspin with hs | hs
    · rw [hs] at hferm
      norm_num at hferm
    · exact hs
  · intro hJ
    obtain ⟨k, hk⟩ := hJ
    rw [hk, hydrogen_neg_one_pow_odd] at hferm
    rcases hspin with hs | hs
    · exact hs
    · rw [hs] at hferm
      norm_num at hferm

/-- The ground rotor level `J = 0` is symmetric, so the fermion condition
admits only the antisymmetric nuclear sign. -/
theorem hydrogen_molecule_ground_level_is_singlet (spinSign : ℤ)
    (hspin : spinSign = 1 ∨ spinSign = -1)
    (hferm : spinSign * ((-1 : ℤ) ^ (0 : ℕ)) = -1) :
    spinSign = -1 :=
  (hydrogen_molecule_rotor_spin_selection 0 spinSign hspin hferm).1 ⟨0, by simp⟩

/-- Rigid-rotor energies `B J (J + 1)` at `J = 1, 2, 3`, and the integer
multiples that relate them to the first gap `2B`. -/
theorem hydrogen_rotor_ladder (B : ℝ) :
    B * (1 * (1 + 1)) = 2 * B ∧
      B * (2 * (2 + 1)) = 6 * B ∧
      B * (3 * (3 + 1)) = 12 * B ∧
      6 * B = 3 * (2 * B) ∧
      12 * B = 6 * (2 * B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Phase temperatures of the three nuclear-spin forms -/

/-- Triple points, normal boiling points, and critical points of parahydrogen,
normal hydrogen, and orthohydrogen, in kelvin. Parahydrogen lies below normal
hydrogen, and normal hydrogen lies below orthohydrogen, at each of the three
changes. The boiling-point shift from para to normal is `0.098 K`, and the
triple-point shift from para to ortho is `0.2047 K`. -/
theorem hydrogen_phase_temperature_order :
    ((13.957 : ℝ) - 13.8033 = 0.1537) ∧
      ((20.369 : ℝ) - 20.271 = 0.098) ∧
      ((14.008 : ℝ) - 13.8033 = 0.2047) ∧
      ((20.38 : ℝ) - 20.271 = 0.109) ∧
      ((33.145 : ℝ) - 32.938 = 0.207) ∧
      ((33.22 : ℝ) - 32.938 = 0.282) ∧
      (13.8033 : ℝ) < 13.957 ∧ (13.957 : ℝ) < 14.008 ∧
      (20.271 : ℝ) < 20.369 ∧ (20.369 : ℝ) < 20.38 ∧
      (32.938 : ℝ) < 33.145 ∧ (33.145 : ℝ) < 33.22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 13.957 - 13.8033)
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 14.008 - 13.957)
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 20.369 - 20.271)
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 20.38 - 20.369)
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 33.145 - 32.938)
  · exact sub_pos.mp (by norm_num : (0 : ℝ) < 33.22 - 33.145)

/-! ### Energy brackets -/

/-- Thermal scale, rotational gap, leading vibrational interval, and the
boiling-point enthalpy of vaporization of one parahydrogen molecule.
`k` and the elementary charge are the exact SI values, and `h` is the exact
SI value. The temperatures and the spectroscopic constants are the handbook
inputs named in the paper. The molar mass is the value used with that
equation of state. -/
theorem hydrogen_molecule_energy_brackets :
    let k : ℝ := 1.380649e-23
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let NA : ℝ := 6.02214076e23
    let kTtrip := k * 13.8033 / e
    let kTboil := k * 20.271 / e
    let kTcrit := k * 32.938 / e
    let gap := (2 * (60.8530 - 3.0622 / 2)) * h * c * 100 / e
    let vib := (4401.213 - 2 * 121.336) * h * c * 100 / e
    let vap := 446.06e3 * 2.01588e-3 / NA / e
    let shift := k * 0.2047 / e
    0.001189 < kTtrip ∧ kTtrip < 0.001190 ∧
      0.001746 < kTboil ∧ kTboil < 0.001747 ∧
      0.002838 < kTcrit ∧ kTcrit < 0.002839 ∧
      kTtrip < kTboil ∧ kTboil < kTcrit ∧
      0.01470 < gap ∧ gap < 0.01472 ∧
      0.5155 < vib ∧ vib < 0.5157 ∧
      0.00931 < vap ∧ vap < 0.00933 ∧
      vap < gap ∧ gap < vib ∧ vib < 4.4779 ∧
      kTcrit < gap ∧
      8 < gap / kTboil ∧ 5 < gap / kTcrit ∧
      shift < 0.0000177 ∧ 800 * shift < gap := by
  dsimp only
  norm_num

/-- A positive gap over a smaller positive temperature is a larger ratio.
The boiling-point bound therefore raises the triple-point bound, and the
critical-point bound lowers neither of them. -/
theorem hydrogen_colder_gap_ratio {gap tCold tHot : ℝ}
    (hgap : 0 < gap) (hc : 0 < tCold) (hh : tCold < tHot) :
    gap / tHot < gap / tCold := by
  exact div_lt_div_of_pos_left hgap hc hh

/-! ### Boltzmann weights -/

private lemma exp_one_gt_27_10 : (27 / 10 : ℝ) < exp 1 := by
  have hs := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
  have hfin : ∑ i ∈ range 5, (1 : ℝ) ^ i / ↑(Nat.factorial i) =
      1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 := by
    simp [sum_range_succ, Nat.factorial]
  have hsum : (27 / 10 : ℝ) < ∑ i ∈ range 5, (1 : ℝ) ^ i / ↑(Nat.factorial i) := by
    rw [hfin]
    norm_num
  exact lt_of_lt_of_le hsum hs

private lemma exp_eight_gt_2700 : (2700 : ℝ) < exp 8 := by
  have hpow : (27 / 10 : ℝ) ^ 8 < exp 1 ^ 8 :=
    pow_lt_pow_left₀ exp_one_gt_27_10 (by norm_num) (by norm_num)
  have h8 : exp 1 ^ 8 = exp 8 := by
    rw [← exp_nat_mul]
    norm_num
  have h27 : (2700 : ℝ) < (27 / 10) ^ 8 := by norm_num
  exact lt_trans h27 (by simpa [h8] using hpow)

private lemma exp_five_gt_140 : (140 : ℝ) < exp 5 := by
  have hpow : (27 / 10 : ℝ) ^ 5 < exp 1 ^ 5 :=
    pow_lt_pow_left₀ exp_one_gt_27_10 (by norm_num) (by norm_num)
  have h5 : exp 1 ^ 5 = exp 5 := by
    rw [← exp_nat_mul]
    norm_num
  have h27 : (140 : ℝ) < (27 / 10) ^ 5 := by norm_num
  exact lt_trans h27 (by simpa [h5] using hpow)

/-- At a gap larger than `8 k_B T`, the weight `9 exp(-gap / k_B T)` of the
`J = 1` triplet level, relative to `J = 0`, is strictly smaller than `1/300`.
At a gap larger than `5 k_B T` the same weight is strictly smaller than `1/15`. -/
theorem hydrogen_equilibrium_population_bounds {x5 x8 : ℝ}
    (h5 : 5 < x5) (h8 : 8 < x8) :
    9 * exp (-x8) < 1 / 300 ∧ 9 * exp (-x5) < 1 / 15 := by
  have h8exp : exp (-x8) < exp (-(8 : ℝ)) := exp_lt_exp.mpr (by linarith)
  have h5exp : exp (-x5) < exp (-(5 : ℝ)) := exp_lt_exp.mpr (by linarith)
  have h8inv : exp (-(8 : ℝ)) < 1 / 2700 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    simpa using exp_eight_gt_2700
  have h5inv : exp (-(5 : ℝ)) < 1 / 140 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    simpa using exp_five_gt_140
  refine ⟨?_, ?_⟩
  · have hlt : 9 * exp (-x8) < 9 * (1 / 2700) := by
      have hnine : (0 : ℝ) < 9 := by norm_num
      exact mul_lt_mul_of_pos_left (lt_trans h8exp h8inv) hnine
    have h300 : 9 * (1 / 2700 : ℝ) = 1 / 300 := by norm_num
    linarith
  · have hlt : 9 * exp (-x5) < 9 * (1 / 140) := by
      have hnine : (0 : ℝ) < 9 := by norm_num
      exact mul_lt_mul_of_pos_left (lt_trans h5exp h5inv) hnine
    have h15 : 9 * (1 / 140 : ℝ) < 1 / 15 := by norm_num
    linarith

/-! ### Covalent-square quanta and the spectroscopic length -/

/-- Floors for the two formal quanta of the covalent square, in electron-volts.
The proton-diagonal inertia is `m_p / 2`, and the mass ratio lies below the
CODATA 2018 upper value `1836.153`. The curvatures are the floors of the
window already used for the wavelength ratio. -/
theorem hydrogen_square_quantum_floors :
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let α : ℝ := 7.2973525693e-3
    let qe2 := (me * c ^ 2 / e) ^ 2 * (0.038273 * α)
    let qp2 := (me * c ^ 2 / e) ^ 2 * (0.016327 * α * 2 / 1836.153)
    (8500 : ℝ) ^ 2 < qe2 ∧ (184 : ℝ) ^ 2 < qp2 := by
  dsimp only
  norm_num

/-- At the critical point, a quantum above `184 eV` stands to `k_B T` in a
ratio strictly above `64000`. The occupation bound `1 / (exp x - 1) < 2 exp(-x)`
for `x ≥ 1` then applies with that `x`. -/
theorem hydrogen_critical_square_ratio {q kT : ℝ}
    (hq : 184 < q) (hkT : 0 < kT) (hkT' : kT < 0.00284) :
    64000 < q / kT := by
  have hden : (184 : ℝ) / 0.00284 < 184 / kT :=
    div_lt_div_of_pos_left (by norm_num) hkT hkT'
  have hnum : 184 / kT < q / kT := div_lt_div_of_pos_right hq hkT
  have h0 : (64000 : ℝ) < 184 / 0.00284 := by norm_num
  exact lt_trans h0 (lt_trans hden hnum)

/-- The occupation of a mode with `x ≥ 64000` is strictly smaller than
`2 exp(-x)`. -/
theorem hydrogen_square_occupation {x : ℝ} (hx : 64000 ≤ x) :
    1 / (exp x - 1) < 2 * exp (-x) :=
  (bose_occupation_limit_and_suppression).2 x (by linarith)

/-- The handbook internuclear distance exceeds a point-lump covalent-square side
read between `1.207 ℓ_E` and `1.209 ℓ_E` by a factor strictly between `158.8`
and `159.1`. Here `ℓ_E = ℏ / (m_e c)` at the CODATA 2018 values. The inequality
records the separation. It is not a rescaling of `ℓ_E` onto the handbook
distance. -/
theorem hydrogen_bond_square_ratio :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let lE : ℝ := hbar / (me * c)
    let r : ℝ := 0.74144e-10
    386.159e-15 < lE ∧ lE < 386.160e-15 ∧
      158.8 < r / (1.209 * 386.160e-15) ∧
      r / (1.207 * 386.159e-15) < 159.1 := by
  dsimp only
  norm_num

/-- On that length window the ratio is trapped between the two endpoint
quotients. A longer side at a longer Compton length gives the smaller ratio. -/
theorem hydrogen_bond_ratio_in_window {lE a r : ℝ}
    (hl0 : 386.159e-15 < lE) (hl1 : lE < 386.160e-15)
    (ha0 : 1.207 * lE < a) (ha1 : a < 1.209 * lE) (hr : 0 < r)
    (hlo : 158.8 < r / (1.209 * 386.160e-15))
    (hhi : r / (1.207 * 386.159e-15) < 159.1) :
    158.8 < r / a ∧ r / a < 159.1 := by
  have hl0' : 0 < lE := lt_trans (by norm_num) hl0
  have ha : 0 < a := lt_trans (mul_pos (by norm_num) hl0') ha0
  have hupper : a < 1.209 * 386.160e-15 := by
    have hℓ : lE < 386.160e-15 := hl1
    have hmul : 1.209 * lE < 1.209 * 386.160e-15 :=
      mul_lt_mul_of_pos_left hℓ (by norm_num)
    exact lt_trans ha1 hmul
  have hlower : 1.207 * 386.159e-15 < a := by
    have hℓ : 386.159e-15 < lE := hl0
    have hmul : 1.207 * 386.159e-15 < 1.207 * lE :=
      mul_lt_mul_of_pos_left hℓ (by norm_num)
    exact lt_trans hmul ha0
  refine ⟨?_, ?_⟩
  · have hdiv : r / (1.209 * 386.160e-15) < r / a :=
      div_lt_div_of_pos_left hr ha hupper
    exact lt_trans hlo hdiv
  · have hdiv : r / a < r / (1.207 * 386.159e-15) :=
      div_lt_div_of_pos_left hr (by norm_num : (0 : ℝ) < 1.207 * 386.159e-15) hlower
    exact lt_trans hdiv hhi

/-! ### Foundational revision: kinetic exclusion, spectroscopic scale bounds, and H₂ singlet bond -/

/-- Kinetic-to-groove energy ratio at the electromagnetic characteristic length `ℓ_E`:
localizing an electron to scale `ℓ_E` carries kinetic energy `T = ℏ² / (2 m_e ℓ_E²)`,
whereas the signed electrostatic groove depth is `|V_groove| = k e² / (4 ℓ_E)`.
With the Bohr radius `a₀ = ℏ² / (m_e k e²)`, their exact ratio is `2 a₀ / ℓ_E`.
Whenever `0 < ℓ_E < a₀`, the kinetic cost strictly exceeds twice the groove depth,
so a quantum electron cannot localize in the classical point-lump groove or square. -/
theorem hydrogen_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hℏ : 0 < ℏ) (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (ke2 / (4 * lE)) = 2 * a0 / lE := by
  rw [ha0]
  field_simp [hme.ne', hke.ne', hlE.ne']
  ring

/-- Whenever `0 < ℓ_E < a₀`, the groove kinetic-to-potential ratio `2 a₀ / ℓ_E` exceeds `2`. -/
theorem hydrogen_kinetic_exceeds_groove {lE a0 : ℝ} (hlE : 0 < lE) (hlt : lE < a0) :
    2 < 2 * a0 / lE := by
  rw [lt_div_iff₀ hlE]
  linarith

/-- Two-body reduced mass on the Euclidean chart: with `μ = m_e m_p / (m_e + m_p)` and
`a₀ = ℏ² / (m_e k e²)`, the hydrogen Bohr radius is `a_H = a₀ (1 + m_e / m_p)` and
the hydrogen Rydberg energy is `Ry_H = Ry_∞ / (1 + m_e / m_p)`. -/
theorem hydrogen_reduced_mass_bohr {ℏ me mp ke2 : ℝ}
    (hme : 0 < me) (hmp : 0 < mp) (hke : 0 < ke2) :
    let μ := me * mp / (me + mp)
    let a0 := ℏ ^ 2 / (me * ke2)
    let aH := ℏ ^ 2 / (μ * ke2)
    let RyInf := me * ke2 ^ 2 / (2 * ℏ ^ 2)
    let RyH := μ * ke2 ^ 2 / (2 * ℏ ^ 2)
    aH = a0 * (1 + me / mp) ∧ (ℏ ≠ 0 → RyH = RyInf / (1 + me / mp)) := by
  dsimp only
  have hsum : me + mp ≠ 0 := by positivity
  constructor
  · field_simp [hme.ne', hmp.ne', hke.ne', hsum]; ring
  · intro hℏ
    field_simp [hme.ne', hmp.ne', hke.ne', hℏ, hsum]; ring

/-- Electron exchange symmetry for the covalent H₂ bond: because the two-electron spin
singlet is antisymmetric (`spinSign = -1`), total fermion antisymmetry
`spinSign * spaceSign = -1` selects the symmetric spatial amplitude (`spaceSign = +1`),
whereas a symmetric triplet (`spinSign = +1`) forces an antisymmetric spatial amplitude
(`spaceSign = -1`) with a midplane node. -/
theorem hydrogen_electron_singlet_spatial_symmetry (spinSign spaceSign : ℤ)
    (_hspin : spinSign = 1 ∨ spinSign = -1)
    (hspace : spaceSign = 1 ∨ spaceSign = -1)
    (hferm : spinSign * spaceSign = -1) :
    (spinSign = -1 → spaceSign = 1) ∧ (spinSign = 1 → spaceSign = -1) := by
  constructor <;> intro hs
  · rw [hs] at hferm
    rcases hspace with h | h <;> simp_all
  · rw [hs] at hferm
    rcases hspace with h | h <;> simp_all

/-- Spectroscopic Lamb-shift upper bound on `ℓ_E`: the first-order signed-channel
`2s–2p` splitting `(2/3) Ry_H (ℓ_E / a₀)` stays below the total observed Lamb shift
`4.375 μeV` only if `ℓ_E / a₀ < 4.83 × 10⁻⁷` (i.e. `ℓ_E < 0.0256 fm`), which rules out
both the Compton length `ℓ_C = ℏ / (m_e c) ≈ 386.16 fm` and the classical electron radius
`r_cl = k e² / (m_e c²) = α ℓ_C ≈ 2.818 fm`. Requiring the splitting to stay below a
`10 kHz` residual (`< 4.14 × 10⁻¹¹ eV`) forces `ℓ_E < 2.5 × 10⁻⁷ fm`. -/
theorem hydrogen_lamb_shift_length_bound {lE : ℝ} (hlE : 0 < lE) :
    let me : ℝ := 9.1093837015e-31
    let mp : ℝ := 1.67262192369e-27
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let α : ℝ := 7.2973525693e-3
    let lC : ℝ := hbar / (me * c)
    let a0 : ℝ := lC / α
    let rcl : ℝ := α * lC
    let RyH : ℝ := (0.5 * α ^ 2 * me * c ^ 2 / e) / (1 + me / mp)
    -- CODATA brackets on Ry_H, a0, lC, r_cl
    (13.5982 < RyH ∧ RyH < 13.5984) ∧
    (52.917e-12 < a0 ∧ a0 < 52.918e-12) ∧
    (2.817e-15 < rcl ∧ rcl < 2.819e-15) ∧
    -- Total Lamb shift bound (< 4.375e-6 eV) forces lE / a0 < 4.83e-7 and lE < 0.0256 fm
    ((2 / 3 : ℝ) * RyH * (lE / a0) < 4.375e-6 → lE / a0 < 4.83e-7 ∧ lE < 0.0256e-15) ∧
    -- Both l_C and r_cl violate the Lamb-shift bound
    (4.375e-6 < (2 / 3 : ℝ) * RyH * (lC / a0)) ∧
    (4.375e-6 < (2 / 3 : ℝ) * RyH * (rcl / a0)) ∧
    -- 10 kHz residual (< 4.14e-11 eV) forces lE < 2.5e-7 fm
    ((2 / 3 : ℝ) * RyH * (lE / a0) < 4.14e-11 → lE < 2.5e-22) := by
  dsimp only
  have hRy : (13.5982 : ℝ) < (0.5 * (7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 /
      1.602176634e-19) / (1 + 9.1093837015e-31 / 1.67262192369e-27) ∧
      (0.5 * (7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 /
      1.602176634e-19) / (1 + 9.1093837015e-31 / 1.67262192369e-27) < 13.5984 := by
    norm_num
  have ha0 : (52.917e-12 : ℝ) < ((1.054571817e-34 : ℝ) / (9.1093837015e-31 * 299792458)) /
      7.2973525693e-3 ∧
      ((1.054571817e-34 : ℝ) / (9.1093837015e-31 * 299792458)) / 7.2973525693e-3 < 52.918e-12 := by
    norm_num
  refine ⟨hRy, ha0, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · intro hbound
    set a0v : ℝ := (1.054571817e-34 / (9.1093837015e-31 * 299792458)) / 7.2973525693e-3
    set Ryv : ℝ := (0.5 * (7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 /
      1.602176634e-19) / (1 + 9.1093837015e-31 / 1.67262192369e-27)
    have ha0pos : 0 < a0v := lt_trans (by norm_num) ha0.1
    have hlampos : 0 < lE / a0v := div_pos hlE ha0pos
    have hlam : lE / a0v < 4.83e-7 := by
      have h1 : (2 / 3 : ℝ) * 13.5982 * (lE / a0v) < (2 / 3 : ℝ) * Ryv * (lE / a0v) := by
        nlinarith [hRy.1]
      linarith
    have hlE_lt : lE < 0.0256e-15 := by
      have hmul : lE < 4.83e-7 * a0v := (div_lt_iff₀ ha0pos).mp hlam
      nlinarith [ha0.2]
    exact ⟨hlam, hlE_lt⟩
  · intro hbound
    set a0v : ℝ := (1.054571817e-34 / (9.1093837015e-31 * 299792458)) / 7.2973525693e-3
    set Ryv : ℝ := (0.5 * (7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 /
      1.602176634e-19) / (1 + 9.1093837015e-31 / 1.67262192369e-27)
    have ha0pos : 0 < a0v := lt_trans (by norm_num) ha0.1
    have hlampos : 0 < lE / a0v := div_pos hlE ha0pos
    have hlam : lE / a0v < 4.6e-12 := by
      have h1 : (2 / 3 : ℝ) * 13.5982 * (lE / a0v) < (2 / 3 : ℝ) * Ryv * (lE / a0v) := by
        nlinarith [hRy.1]
      linarith
    have hmul : lE < 4.6e-12 * a0v := (div_lt_iff₀ ha0pos).mp hlam
    nlinarith [ha0.2]

/-- Rutherford scattering contradiction of `ℓ_E = ℏ / (m_e c)`: the Compton barrier
`r_{E,0}^null ≈ 0.54577 ℓ_C` exceeds `210 fm`, while the first inner equilibrium shell
`r_{E,0}^eq ≈ 0.048175 ℓ_C` lies below `19 fm`. Consequently the classical Rutherford
turning distance `29 fm < d_lab < 30 fm` of `7.69 MeV` α particles on gold sits strictly
inside the first negative-time reversed layer `(r_{E,0}^eq, r_{E,0}^null)`, where like
charges attract rather than repel. -/
theorem hydrogen_rutherford_contradicts_compton_scale {d_lab : ℝ}
    (hd0 : 29e-15 < d_lab) (hd1 : d_lab < 30e-15) :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let lC : ℝ := hbar / (me * c)
    0.04818 * lC < d_lab ∧ d_lab < 0.5457 * lC := by
  dsimp only
  constructor <;> norm_num at * <;> linarith

/-- Reissner–Nordström charge spacetime length `ℓ_Q = √(G k) e / c² = √α ℓ_P`
(`ℓ_Q² = α ℏ G / c³`), the parameter-free electromagnetic counterpart of `ℓ_G = G M / c²`.
On CODATA 2018 values, `1.380 × 10⁻³⁶ m < ℓ_Q < 1.382 × 10⁻³⁶ m`,
`2.60 × 10⁻²⁶ < ℓ_Q / a₀ < 2.62 × 10⁻²⁶`, and the resulting first-order `2s–2p` signed
shift lies strictly below `10⁻²⁴ eV`. -/
theorem hydrogen_charge_spacetime_length_bounds :
    let hbar : ℝ := 1.054571817e-34
    let G : ℝ := 6.67430e-11
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let me : ℝ := 9.1093837015e-31
    let a0 : ℝ := (hbar / (me * c)) / α
    let lQ2 : ℝ := α * hbar * G / c ^ 3
    (1.380e-36 : ℝ) ^ 2 < lQ2 ∧ lQ2 < (1.382e-36 : ℝ) ^ 2 ∧
      (2.60e-26 : ℝ) ^ 2 < lQ2 / a0 ^ 2 ∧ lQ2 / a0 ^ 2 < (2.62e-26 : ℝ) ^ 2 ∧
      (2 / 3 : ℝ) * 13.6 * 2.62e-26 < 1e-24 := by
  dsimp only
  norm_num

/-- Born–Oppenheimer H₂ equilibrium internuclear distance and rotational constant:
at `R_e = 1.40112 a₀`, `R_e` sits strictly in `(0.7414 Å, 0.7415 Å)` (matching
Huber–Herzberg `0.74144 Å`), the Wang scaled covalent-singlet minimum `1.412 a₀` sits
within `0.8%` of `0.74144 Å`, and the equilibrium rotational constant
`B_e = ℏ / (4 π c (m_H / 2) r_e²)` (with `m_H = m_p + m_e` and `r_e = 0.74144 Å`)
lies strictly between `60.85 cm⁻¹` and `60.86 cm⁻¹` (matching Huber–Herzberg
`60.8530 cm⁻¹`). -/
theorem hydrogen_molecule_bo_bond_and_rotational_constant :
    let me : ℝ := 9.1093837015e-31
    let mp : ℝ := 1.67262192369e-27
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let a0 : ℝ := (hbar / (me * c)) / α
    let reObs : ℝ := 0.74144e-10
    let ReBO : ℝ := 1.40112 * a0
    let ReWang : ℝ := 1.412 * a0
    0.7414e-10 < ReBO ∧ ReBO < 0.7415e-10 ∧
      |ReWang - reObs| / reObs < 0.008 ∧
      -- Using 3.14159265 < π < 3.14159266 to bracket B_e = ℏ / (4 π c ((mp+me)/2) r_e^2) / 100
      60.85 < hbar / (4 * 3.14159266 * c * ((mp + me) / 2) * reObs ^ 2) / 100 ∧
      hbar / (4 * 3.14159265 * c * ((mp + me) / 2) * reObs ^ 2) / 100 < 60.86 := by
  dsimp only
  norm_num

end DoubleSpacetimeTheory
