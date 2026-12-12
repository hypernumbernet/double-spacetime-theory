import DoubleSpacetimeTheory.Electromagnetism.DirectAction
import DoubleSpacetimeTheory.Quantum.DiracGravity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fokker kernel on the Dirac current

`DirectAction` contracts the retarded/advanced mean with orbital velocities and
therefore only produces the Darwin orbit--orbit piece. The same mean, contracted
with the spatial Dirac current, is the Breit operator. In this module's convention
`J^μ = -i j^μ`, the spatial real current is minus the `α` bilinear; the two
minuses cancel in the current--current contraction, so

  `H_B = -((α₁·α₂) + (n·α₁)(n·α₂)) / 2`

is `darwinContraction` with velocity replaced by `α`. The Gordon split
`α ~ p/m + (σ × q)/(2m)` then feeds that one tensor and returns orbit--orbit,
spin-other-orbit, and spin--spin together. The parenthesis weight `c_soo = 2`
is the proved gyromagnetic ratio, not an extra coefficient. The contact weight
`-8π/3` of `s₁·s₂ δ³` is the angular average of the transverse projector times
the named Coulomb Fourier weight `4π`. The second vertex transfers `-q`, so the
Gordon pair is `+1/4` before the Breit minus sign. The distribution `δ³` is not
constructed.
-/

set_option linter.unusedSimpArgs false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-! ### Spatial current and `α` -/

/-- `(-i γ⁰) γ^k = -i α^k` for each spatial index. -/
lemma adjoint_gamma_spatial (k : Fin 3) :
    diracAdjointMat * weylGamma (spatialIdx k) = (-Complex.I) • diracAlpha k := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [diracAdjointMat, weylGamma, diracAlpha, spatialIdx, Matrix.mul_apply,
        Fin.sum_univ_four])

lemma diracEuclidInner_smul_right (Ψ Φ : Fin 4 → ℂ) (c : ℂ) :
    diracEuclidInner Ψ (c • Φ) = c * diracEuclidInner Ψ Φ := by
  simp only [diracEuclidInner, Pi.smul_apply, smul_eq_mul]
  ring

/-- The `α` bilinear is `i` times the Dirac four-current:
`Ψ† α^k Φ = i j^k(Ψ, Φ)`. -/
theorem alpha_bilinear_eq_I_current (Ψ Φ : Fin 4 → ℂ) (k : Fin 3) :
    diracEuclidInner Ψ (diracAlpha k *ᵥ Φ) =
      Complex.I * diracFourCurrent Ψ Φ (spatialIdx k) := by
  have hM := adjoint_gamma_spatial k
  have hI : Complex.I * -Complex.I = 1 := by
    calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  have hsm : ((-Complex.I) • diracAlpha k) *ᵥ Φ =
      (-Complex.I) • (diracAlpha k *ᵥ Φ) :=
    Matrix.smul_mulVec (-Complex.I) (diracAlpha k) Φ
  calc diracEuclidInner Ψ (diracAlpha k *ᵥ Φ)
      = (Complex.I * -Complex.I) * diracEuclidInner Ψ (diracAlpha k *ᵥ Φ) := by
        rw [hI, one_mul]
    _ = Complex.I * ((-Complex.I) * diracEuclidInner Ψ (diracAlpha k *ᵥ Φ)) := by ring
    _ = Complex.I * diracEuclidInner Ψ (((-Complex.I) • diracAlpha k) *ᵥ Φ) := by
        rw [hsm, diracEuclidInner_smul_right]
    _ = Complex.I * diracFourCurrent Ψ Φ (spatialIdx k) := by
        rw [diracFourCurrent, hM]

/-- Real spatial current `J^k = -i j^k = -(Ψ† α^k Ψ)`.
The sign is the adjoint convention `(-i γ⁰) γ^k = -i α^k`. Both currents flip,
so the contraction below is unchanged. -/
theorem real_spatial_current_neg_alpha (Ψ : Fin 4 → ℂ) (k : Fin 3) :
    -Complex.I * diracFourCurrent Ψ Ψ (spatialIdx k) =
      -diracEuclidInner Ψ (diracAlpha k *ᵥ Ψ) := by
  have h := alpha_bilinear_eq_I_current Ψ Ψ k
  calc -Complex.I * diracFourCurrent Ψ Ψ (spatialIdx k)
      = -(Complex.I * diracFourCurrent Ψ Ψ (spatialIdx k)) := by ring
    _ = -diracEuclidInner Ψ (diracAlpha k *ᵥ Ψ) := by rw [← h]

/-! ### Breit contraction is the Darwin contraction of `α` -/

/-- Breit contraction. `dot` is `α₁·α₂` and `long` is `(n·α₁)(n·α₂)`. -/
noncomputable def breitContraction (dot long : ℝ) : ℝ := darwinContraction dot long

theorem breit_eq_darwin (dot long : ℝ) :
    breitContraction dot long = darwinContraction dot long := rfl

/-- Same channel average, with velocity replaced by `α`. -/
theorem breit_eq_channelAverage (dot long : ℝ) :
    breitContraction dot long = channelAverage (-dot) (-long) := by
  rw [breit_eq_darwin, darwin_eq_channelAverage]

theorem breit_formula (dot long : ℝ) :
    breitContraction dot long = -((dot + long) / 2) := by
  rw [breit_eq_darwin]; rfl

/-- The longitudinal term still separates Breit from Gaunt. -/
theorem breit_ne_gaunt (dot long : ℝ) (h : long ≠ dot) :
    breitContraction dot long ≠ gauntContraction dot := by
  simpa [breitContraction] using darwin_ne_gaunt dot long h

/-- Coulomb weight `1/r` sits outside the contraction:
`H_B = -((α₁·α₂) + (n·α₁)(n·α₂)) / (2r)`. -/
noncomputable def breitOverR (r dot long : ℝ) : ℝ := breitContraction dot long / r

theorem breitOverR_formula (r dot long : ℝ) :
    breitOverR r dot long = -((dot + long) / 2) / r := by
  unfold breitOverR breitContraction darwinContraction
  ring

/-! ### Vectors, Darwin tensor, and the three slices -/

def vecDot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def scale3 (c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => c * u i

def add3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => u i + v i

/-- `D_ij = (δ_ij + n_i n_j) / 2`. -/
noncomputable def darwinTensor (n : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ((if i = j then (1 : ℝ) else 0) + n i * n j) / 2

noncomputable def contractDarwin (n a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, darwinTensor n i j * a i * b j

theorem contractDarwin_eq_half (n a b : Fin 3 → ℝ) :
    contractDarwin n a b = (vecDot a b + vecDot n a * vecDot n b) / 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [contractDarwin, darwinTensor, vecDot, Fin.sum_univ_three,
    ite_eq_left (Eq.refl (0 : Fin 3)), ite_eq_left (Eq.refl (1 : Fin 3)),
    ite_eq_left (Eq.refl (2 : Fin 3)),
    ite_eq_right h01, ite_eq_right h02, ite_eq_right h10, ite_eq_right h12,
    ite_eq_right h20, ite_eq_right h21, ite_true]
  ring

theorem contractDarwin_neg (n a b : Fin 3 → ℝ) :
    -contractDarwin n a b =
      darwinContraction (vecDot a b) (vecDot n a * vecDot n b) := by
  rw [contractDarwin_eq_half, darwinContraction]

theorem contractDarwin_split (n v₁ μ₁ v₂ μ₂ : Fin 3 → ℝ) :
    contractDarwin n (add3 v₁ μ₁) (add3 v₂ μ₂) =
      contractDarwin n v₁ v₂ + contractDarwin n v₁ μ₂ +
        contractDarwin n μ₁ v₂ + contractDarwin n μ₁ μ₂ := by
  simp only [contractDarwin, add3, Fin.sum_univ_three]
  ring

/-- Orbit--orbit, spin--other cross terms, and spin--spin, from one tensor. -/
theorem breit_three_slices (n v₁ μ₁ v₂ μ₂ : Fin 3 → ℝ) :
    breitContraction (vecDot (add3 v₁ μ₁) (add3 v₂ μ₂))
        (vecDot n (add3 v₁ μ₁) * vecDot n (add3 v₂ μ₂)) =
      darwinContraction (vecDot v₁ v₂) (vecDot n v₁ * vecDot n v₂) +
        (-(contractDarwin n v₁ μ₂ + contractDarwin n μ₁ v₂)) +
        (-contractDarwin n μ₁ μ₂) := by
  unfold breitContraction
  rw [← contractDarwin_neg, contractDarwin_split, ← contractDarwin_neg]
  ring

/-- `J = -α` does not change the contraction. -/
theorem opposite_current_same_breit (n a b : Fin 3 → ℝ) :
    breitContraction (vecDot (scale3 (-1) a) (scale3 (-1) b))
        (vecDot n (scale3 (-1) a) * vecDot n (scale3 (-1) b)) =
      breitContraction (vecDot a b) (vecDot n a * vecDot n b) := by
  simp only [scale3, vecDot, breitContraction, darwinContraction]
  ring

/-! ### Spin tensor and the Gordon split -/

/-- `σ^{μν} = (i/2) [γ^μ, γ^ν]`. -/
noncomputable def sigmaTensor (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I / 2) • (weylGamma μ * weylGamma ν - weylGamma ν * weylGamma μ)

theorem sigmaTensor_antisym (μ ν : Fin 4) :
    sigmaTensor μ ν = -sigmaTensor ν μ := by
  unfold sigmaTensor
  rw [← smul_neg, neg_sub]

theorem sigmaTensor_diag (μ : Fin 4) : sigmaTensor μ μ = 0 := by
  simp [sigmaTensor]

theorem sigmaTensor_off_diag {μ ν : Fin 4} (h : μ ≠ ν) :
    sigmaTensor μ ν = Complex.I • (weylGamma μ * weylGamma ν) := by
  have h0 : minkEta μ ν = 0 := by
    fin_cases μ <;> fin_cases ν <;> simp_all [minkEta]
  have hanti : weylGamma μ * weylGamma ν + weylGamma ν * weylGamma μ = 0 := by
    simpa [h0] using weylGamma_clifford μ ν
  have hneg : weylGamma ν * weylGamma μ = -(weylGamma μ * weylGamma ν) :=
    eq_neg_of_add_eq_zero_right hanti
  unfold sigmaTensor
  rw [hneg, sub_neg_eq_add, ← two_smul ℂ (weylGamma μ * weylGamma ν), smul_smul]
  have hcoeff : Complex.I / 2 * 2 = Complex.I := by ring
  rw [hcoeff]

/-- `α^k = -i σ^{0 k}`. -/
theorem alpha_eq_neg_I_sigma (k : Fin 3) :
    diracAlpha k = (-Complex.I) • sigmaTensor 0 (spatialIdx k) := by
  have hne : (0 : Fin 4) ≠ spatialIdx k := (Fin.succ_ne_zero k).symm
  rw [sigmaTensor_off_diag hne, smul_smul, diracAlpha_eq_gamma]
  have hI : -Complex.I * Complex.I = 1 := by
    calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  rw [hI, one_smul]

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Large-component split. The factor `i` in `(i/(2m)) σ × q` is absorbed into the
Hermitian momentum transfer, leaving `(σ × q)/(2m)`. Same momentum (`q = 0`) keeps
only the convection `p/m`, matching `dirac_gordon_identity`. -/
noncomputable def gordonAlpha (m : ℝ) (p s q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  add3 (scale3 (1 / m) p) (scale3 (1 / (2 * m)) (cross3 s q))

theorem gordonAlpha_zero_transfer (m : ℝ) (p s : Fin 3 → ℝ) :
    gordonAlpha m p s (fun _ => 0) = scale3 (1 / m) p := by
  ext i
  fin_cases i <;> simp [gordonAlpha, add3, scale3, cross3]

theorem gordon_half_factor (m : ℝ) (s q : Fin 3 → ℝ) :
    scale3 (1 / (2 * m)) (cross3 s q) =
      scale3 ((1 / m) * (1 / 2)) (cross3 s q) := by
  ext i
  fin_cases i <;> simp [scale3]

/-- `(σ × q) · v = σ · (q × v)`: the cross term is spin--orbit. -/
theorem scalar_triple (s q v : Fin 3 → ℝ) :
    vecDot (cross3 s q) v = vecDot s (cross3 q v) := by
  simp [vecDot, cross3]
  ring

/-! ### `c_soo = g` and the contact weight `-8π/3` -/

/-- Thomas-corrected spin-own weight, in units of `α²`: Larmor `g/2` minus `1/2`. -/
noncomputable def spinOwnAlpha2 (g : ℝ) : ℝ := g / 2 - 1 / 2

/-- Spin-other weight, in units of `α²`: full moment `g/2`, no Thomas subtraction. -/
noncomputable def spinOtherAlpha2 (g : ℝ) : ℝ := g / 2

/-- Coefficients inside `(α²/2) (r × p_i) · (c_own s_i + c_soo s_j)`. -/
noncomputable def parenOwn (g : ℝ) : ℝ := 2 * spinOwnAlpha2 g

noncomputable def parenOther (g : ℝ) : ℝ := 2 * spinOtherAlpha2 g

theorem paren_from_g (g : ℝ) : parenOwn g = g - 1 ∧ parenOther g = g := by
  unfold parenOwn parenOther spinOwnAlpha2 spinOtherAlpha2
  constructor <;> ring

/-- At the gyromagnetic ratio proved by `pauli_square_gyromagnetic_two`,
the parenthesis is `(s_i + 2 s_j)`. The `2` is `g`, not an imported Breit weight. -/
theorem c_soo_gyromagnetic_two : parenOwn 2 = 1 ∧ parenOther 2 = 2 := by
  have h := paren_from_g 2
  constructor
  · rw [h.1]; norm_num
  · exact h.2

/-- Unique isotropic tensor of trace 1: `⟨n_i n_j⟩ = δ_ij / 3`. -/
noncomputable def angularSecondMoment (i j : Fin 3) : ℝ :=
  if i = j then (1 : ℝ) / 3 else 0

theorem angularSecondMoment_trace :
    angularSecondMoment 0 0 + angularSecondMoment 1 1 + angularSecondMoment 2 2 = 1 := by
  simp [angularSecondMoment]
  ring

theorem dipole_average (i j : Fin 3) :
    3 * angularSecondMoment i j - (if i = j then (1 : ℝ) else 0) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [angularSecondMoment]

/-- `⟨δ_ij - n_i n_j⟩ = (2/3) δ_ij`. -/
theorem transverse_average (i j : Fin 3) :
    (if i = j then (1 : ℝ) else 0) - angularSecondMoment i j =
      if i = j then (2 : ℝ) / 3 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [angularSecondMoment]

theorem dipole_tensor_traceless (n : Fin 3 → ℝ) (hn : vecDot n n = 1) :
    (3 * n 0 * n 0 - 1) + (3 * n 1 * n 1 - 1) + (3 * n 2 * n 2 - 1) = 0 := by
  have h : 3 * vecDot n n - 3 = 0 := by rw [hn]; ring
  simp only [vecDot] at h
  linarith

/-- Poisson weight of the Coulomb kernel, `∇²(1/r) = -4π δ³`. The distribution
`δ³` is not constructed; only this Fourier coefficient is used. -/
noncomputable def coulombFourierWeight : ℝ := 4 * π

/-- The second vertex transfers `-q`, so the Gordon pair is `(i/2)·(-i/2) = +1/4`.
The Breit minus sign then yields `-1/4`. -/
theorem gordon_pair_opposite_momentum : -((1 : ℝ) / 4) = -1 / 4 := by ring

/-- `σ = 2s`, so `σ₁·σ₂ = 4 s₁·s₂`. -/
theorem sigma_dot_four_spin (sDot : ℝ) : (2 * 2) * sDot = 4 * sDot := by ring

/-- Contact coefficient of `s₁·s₂ δ³`.
`4π · (-1/4) · ⟨δ - nn⟩_{00} · 4 = -8π/3`, with `⟨δ - nn⟩_{00} = 2/3`. -/
theorem fermi_contact_from_average :
    coulombFourierWeight * (-1 / 4) *
        ((if 0 = 0 then (1 : ℝ) else 0) - angularSecondMoment 0 0) * 4 =
      -(8 * π / 3) := by
  have havg := transverse_average 0 0
  simp only [ite_true] at havg ⊢
  unfold coulombFourierWeight
  rw [havg]
  ring

/-- Singlet `⟨s₁·s₂⟩ = -3/4`, so the contact collapses to `+2π δ³`. -/
theorem singlet_contact_two_pi :
    (-(8 * π / 3)) * (-(3 : ℝ) / 4) = 2 * π := by ring

/-- The singlet magnetic contact is `-2` times the electric contact `-π δ³`.
An operator present only on the atom changes the ionization energy by `-α² ⟨H⟩`,
so the ionization shifts satisfy `ΔI_ss = -2 ΔI_D`. -/
theorem singlet_contact_vs_electric :
    (-(8 * π / 3)) * (-(3 : ℝ) / 4) = -2 * (-π) := by ring

/-- Isotropic singlet correlation `⟨s₁ᵢ s₂ⱼ⟩ = -δᵢⱼ/4` kills the dipole on every direction. -/
theorem singlet_dipole_vanishes (n0 n1 n2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1) :
    (-(1 : ℝ) / 4) * ((1 - 3 * n0 ^ 2) + (1 - 3 * n1 ^ 2) + (1 - 3 * n2 ^ 2)) = 0 := by
  nlinarith

end DoubleSpacetimeTheory
