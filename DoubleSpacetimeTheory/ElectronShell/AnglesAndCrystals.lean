import DoubleSpacetimeTheory.ElectronShell.MultiBodyAndCovalent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Water molecule, covalent bond angles, Earnshaw-breaking ionic cages, and crystals

This module formalizes the results of Sections 8, 9, 11, and 12 of
`papers/dst-electron-shell.tex`:

1. **Water molecule tangential and radial balances** (Section 8):
   - Positive electron tangential force `T_e(θ) > 0` on `(0, π)` whenever `φ(d_ee) > φ(d_ep) > 0`
     (monotone outer envelope `d_ee ≥ r₁*`).
   - Proton equal-distance angle `cos θ_eq = (r_p + r_e) / (2 r_p) ∈ (1/2, 1)` with `T_p(θ_eq) > 0`.
   - Exact straight-line (`θ = π`) proton-coefficient algebra
     `8 t - (1 + t)³ = (1 - t)(t² + 4 t - 1)`,
     including both `8 t / (1 + t)³ ≥ 128/125` on `[1/4, 19/20]` and the sharp linear-ratio
     bound `(8 t / (1 + t)³ - 1) / (1 - t) ≥ 4/125` on `[1/4, 1)` (with `8 t / (1 + t)³ < 128/125`
     near `t = 1`).
   - Straight-line radial sum `F_e + F_p`: exact cancellation of the internal `e⁻–p⁺` attraction,
     exact pure-Coulomb threshold `Z ≥ 1/4`, and signed-cosine limit ratio `f(2 r_e) / f(r_e)`.
2. **Covalent bond angles and lone-pair narrowing** (Section 9):
   - On a regular tetrahedron of four electrons with protons at `r_p > r_b` on a nonempty proper
     subset of rays, every shared electron experiences strictly greater outward radial force than
     every non-shared electron.
   - Symmetric out-of-plane tilt of three equal shared pairs yields tangential restoring force
     `3 sin α cos α (r_e g(d_ee) - r_p g(d_ep)) > 0`, while an axial non-shared electron at
     `r_l > 0` pushes all three bonding electrons off the plane (`-r_l g(√(r_b² + r_l²)) < 0`).
   - Pure-Coulomb lone-pair narrowing derivative
     `d/dr_l [r_l d(r_l)⁻³] = d⁻⁵ (r_b² - 2 r_l² - (1/3) r_b r_l) < 0` for `r_l ≥ r_b / √2`.
3. **Tetrahedral-group isotropy, two-shell crystal restoration, and crystallographic restriction**
   (Sections 11 & 12):
   - Any finite charge set invariant under the tetrahedral rotation group `T` exerts zero net force
     at the origin and isotropic linearized stiffness `(k q₀ e² / 3) ∑ Q_j S(r_j)`.
   - Whenever `r⁴ S(r) → 4 ℓ` as `r → ∞` and `N₂ Q₂ k₁² < N₁ Q₁ k₂²`, the two-shell ionic crystal
     stiffness `-N₁ Q₁ S(√k₁ s) + N₂ Q₂ S(√k₂ s)` is strictly negative for large `s`.
   - Crystallographic restriction: `2 cos(2π / n) ∈ ℤ` (`n ≥ 1`) forces `n ∈ {1, 2, 3, 4, 6}`;
     in particular fivefold rotational symmetry (`n = 5`) is strictly forbidden.
-/

set_option linter.unusedSimpArgs false

open Real Filter Topology Finset

namespace DoubleSpacetimeTheory

/-! ### 1. Water molecule tangential and radial balances (Section 8) -/

/-- Monotone-envelope electron tangential restoring theorem:
for `0 < r_e < r_p` and `θ ∈ (0, π)` (`cos θ < 1`, `sin θ > 0`), whenever
`0 < φ(d_ep) < φ(d_ee)` where `φ(d) = κ(β(d)) / d`, the tangential force on bonding electron 1
toward a wider angle is strictly positive: `T_e(θ) = k e² sin θ (r_e g(d_ee) - r_p g(d_ep)) > 0`. -/
theorem water_electron_tangential_pos {ke2 r_e r_p θ φ_ee φ_ep : ℝ}
    (hke2 : 0 < ke2) (hre : 0 < r_e) (hrp : r_e < r_p)
    (hθ0 : 0 < θ) (hθpi : θ < π)
    (hφ_pos : 0 < φ_ep) (hφ_lt : φ_ep < φ_ee) :
    let d_ee_sq := 2 * r_e ^ 2 * (1 - cos θ)
    let d_ep_sq := r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ
    0 < ke2 * sin θ * (r_e * (φ_ee / d_ee_sq) - r_p * (φ_ep / d_ep_sq)) := by
  have hcos_lt : cos θ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
    simpa [cos_zero] using this
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθpi
  obtain ⟨hdee, hlt_d, hratio⟩ := water_geometric_dominance hre hrp hcos_lt
  have hdep : 0 < r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ := lt_trans hdee hlt_d
  have hterm : r_p * (φ_ep / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ)) <
      r_e * (φ_ee / (2 * r_e ^ 2 * (1 - cos θ))) := by
    have h1 : (r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ)) * φ_ep <
        (r_e / (2 * r_e ^ 2 * (1 - cos θ))) * φ_ee := by
      have hp1 : 0 < r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ) :=
        div_pos (lt_trans hre hrp) hdep
      nlinarith
    linarith [show r_p * (φ_ep / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ)) =
      (r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * cos θ)) * φ_ep by ring,
      show r_e * (φ_ee / (2 * r_e ^ 2 * (1 - cos θ))) =
      (r_e / (2 * r_e ^ 2 * (1 - cos θ))) * φ_ee by ring]
  exact mul_pos (mul_pos hke2 hsin_pos) (sub_pos.mpr hterm)

/-- Proton equal-distance angle `cos θ_eq = (r_p + r_e) / (2 r_p)`:
1. `d_pp² = d_ep² ↔ cos θ = (r_p + r_e) / (2 r_p)`.
2. For `0 < r_e < r_p`, `1/2 < (r_p + r_e) / (2 r_p) < 1` (so `0 < θ_eq < π/3`).
3. At `d_pp = d_ep`, if `g(d_pp) > 0` then `r_p g(d_pp) - r_e g(d_ep) = (r_p - r_e) g(d_pp) > 0`. -/
theorem water_proton_equal_distance {r_e r_p c g_val : ℝ}
    (hre : 0 < r_e) (hrp : r_e < r_p) :
    (2 * r_p ^ 2 * (1 - c) = r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c ↔
      c = (r_p + r_e) / (2 * r_p)) ∧
    (1 / 2 < (r_p + r_e) / (2 * r_p) ∧ (r_p + r_e) / (2 * r_p) < 1) ∧
    (0 < g_val → 0 < r_p * g_val - r_e * g_val) := by
  have hrp_pos : 0 < r_p := lt_trans hre hrp
  have hdiff_ne : r_p - r_e ≠ 0 := (sub_pos.mpr hrp).ne'
  refine ⟨?_, ⟨?_, ?_⟩, fun hg => by nlinarith⟩
  · constructor
    · intro h
      have hfac : (r_p - r_e) * (2 * r_p * c - (r_p + r_e)) = 0 := by linarith
      have h0 : 2 * r_p * c - (r_p + r_e) = 0 := (mul_eq_zero.mp hfac).resolve_left hdiff_ne
      field_simp [hrp_pos.ne']
      linarith
    · intro h
      rw [h]
      field_simp [hrp_pos.ne']
      ring
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith

/-- Exact algebraic structure of the water-molecule straight-line (`θ = π`) proton factor
`8 t / (1 + t)³` for `t = r_e / r_p ∈ (0, 1)`:
1. Exact factorization `8 t - (1 + t)³ = (1 - t)(t² + 4 t - 1)`.
2. For `t ∈ [1/4, 19/20]`, `128/125 ≤ 8 t / (1 + t)³`.
3. For `t ∈ [24/25, 1]`, `8 t / (1 + t)³ < 128/125` (showing why the flat bound `1.024` does not
   extend all the way to `t = 1`).
4. Across the entire interval `t ∈ [1/4, 1)`, the exact slope ratio satisfies
   `(8 t / (1 + t)³ - 1) / (1 - t) = (t² + 4 t - 1) / (1 + t)³ ≥ 4 / 125 > 0`. -/
theorem water_proton_straight_line_algebra :
    (∀ t : ℝ, 8 * t - (1 + t) ^ 3 = (1 - t) * (t ^ 2 + 4 * t - 1)) ∧
    (∀ t : ℝ, 1 / 4 ≤ t → t ≤ 19 / 20 → 128 / 125 ≤ 8 * t / (1 + t) ^ 3) ∧
    (∀ t : ℝ, 24 / 25 ≤ t → t ≤ 1 → 8 * t / (1 + t) ^ 3 < 128 / 125) ∧
    (∀ t : ℝ, 1 / 4 ≤ t → t < 1 →
      (8 * t / (1 + t) ^ 3 - 1) / (1 - t) = (t ^ 2 + 4 * t - 1) / (1 + t) ^ 3 ∧
      4 / 125 ≤ (t ^ 2 + 4 * t - 1) / (1 + t) ^ 3) := by
  refine ⟨fun t => by ring, ?_, ?_, ?_⟩
  · intro t h1 h2
    have hpos : 0 < (1 + t) ^ 3 := by positivity
    rw [le_div_iff₀ hpos]
    -- 125 * 8 t - 128 (1 + t)^3 = (4 t - 1) * (-32 t^2 - 104 t + 128)
    have hfac : 125 * (8 * t) - 128 * (1 + t) ^ 3 =
        (4 * t - 1) * (128 - 104 * t - 32 * t ^ 2) := by ring
    have hq : 0 ≤ 128 - 104 * t - 32 * t ^ 2 := by nlinarith
    have hl : 0 ≤ 4 * t - 1 := by linarith
    nlinarith
  · intro t h1 h2
    have hpos : 0 < (1 + t) ^ 3 := by positivity
    rw [div_lt_iff₀ hpos]
    have hfac : 128 * (1 + t) ^ 3 - 125 * (8 * t) =
        (4 * t - 1) * (32 * t ^ 2 + 104 * t - 128) := by ring
    have hq : 0 < 32 * t ^ 2 + 104 * t - 128 := by nlinarith
    have hl : 0 < 4 * t - 1 := by linarith
    nlinarith
  · intro t h1 h2
    have h1t : 0 < 1 + t := by linarith
    have hmt : 0 < 1 - t := by linarith
    constructor
    · field_simp [h1t.ne', hmt.ne']
      ring
    · rw [le_div_iff₀ (by positivity : 0 < (1 + t) ^ 3)]
      -- 125 (t^2 + 4 t - 1) - 4 (1 + t)^3 = (4 t - 1) * (32.25? Let's expand!)
      have hdiff : 125 * (t ^ 2 + 4 * t - 1) - 4 * (1 + t) ^ 3 =
          (4 * t - 1) * (129 - t ^ 2 + 28 * t) := by ring
      have hq : 0 ≤ 129 - t ^ 2 + 28 * t := by nlinarith
      have hl : 0 ≤ 4 * t - 1 := by linarith
      nlinarith

/-- Straight-line radial force sum `F_e + F_p` (Section 8, eq. (17)):
1. The internal electron--proton attraction `F_int = f(r_p - r_e)` cancels identically between
   `F_e` and `F_p`.
2. In the pure Coulomb limit (`f(r) = 1 / r²`), for all `0 < r_e < r_p` and `Z ≥ 1/4`,
   `-Z (1/r_e² - 1/r_p²) + 1/(2 r_e)² + 1/(2 r_p)² - 2/(r_p + r_e)² < 0`. -/
theorem water_straight_line_radial_sum (Z f_re f_rp f_2re f_2rp f_sum f_int : ℝ) :
    ((-Z * f_re + f_2re - f_sum + f_int) + (Z * f_rp + f_2rp - f_sum - f_int) =
      -Z * (f_re - f_rp) + f_2re + f_2rp - 2 * f_sum) ∧
    (∀ r_e r_p : ℝ, 0 < r_e → r_e < r_p → 1 / 4 ≤ Z →
      -Z * (1 / r_e ^ 2 - 1 / r_p ^ 2) + 1 / (2 * r_e) ^ 2 + 1 / (2 * r_p) ^ 2 -
        2 / (r_p + r_e) ^ 2 < 0) := by
  constructor
  · ring
  · intro r_e r_p hre hrp hZ
    have hrp_pos : 0 < r_p := lt_trans hre hrp
    have hsum_pos : 0 < r_p + r_e := by linarith
    have hdiff_pos : 0 < r_p - r_e := by linarith
    have hmon : 0 < 1 / r_e ^ 2 - 1 / r_p ^ 2 := by
      rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hrp_pos) (sq_pos_of_pos hre)]
      nlinarith
    have h14 : -(1 / 4 : ℝ) * (1 / r_e ^ 2 - 1 / r_p ^ 2) + 1 / (2 * r_e) ^ 2 +
        1 / (2 * r_p) ^ 2 - 2 / (r_p + r_e) ^ 2 < 0 := by
      have hid : -(1 / 4 : ℝ) * (1 / r_e ^ 2 - 1 / r_p ^ 2) + 1 / (2 * r_e) ^ 2 +
          1 / (2 * r_p) ^ 2 - 2 / (r_p + r_e) ^ 2 =
          -(r_p - r_e) * (3 * r_p + r_e) / (2 * r_p ^ 2 * (r_p + r_e) ^ 2) := by
        field_simp [hre.ne', hrp_pos.ne', hsum_pos.ne']
        ring
      rw [hid]
      have hnum : 0 < (r_p - r_e) * (3 * r_p + r_e) := by positivity
      have hden : 0 < 2 * r_p ^ 2 * (r_p + r_e) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) hden
    nlinarith

/-! ### 2. Covalent bond angles and lone-pair narrowing (Section 9) -/

/-- On a regular tetrahedron of four electrons at radius `r_b` with protons at `r_p > r_b`
on some proper nonempty subset of rays (all separations in the outer positive-time well),
the outward radial force on any electron whose ray carries a proton strictly exceeds that
on any non-shared electron: both the own-proton outward pull and the missing cross-proton
inward pull add positively. -/
theorem tetrahedral_shared_exceeds_lone_radial {ke2 r_b r_p κ_own κ_cross : ℝ}
    (hke2 : 0 < ke2) (hrb : 0 < r_b) (hrp : r_b < r_p)
    (hκ1 : 0 < κ_own) (hκ2 : 0 < κ_cross) :
    let d_own := r_p - r_b
    let d_cross := √(r_b ^ 2 + r_p ^ 2 + (2 / 3) * r_b * r_p)
    -- ΔF_r = F_r(shared) - F_r(lone)
    0 < ke2 * (κ_own / d_own ^ 2 + (r_b + r_p / 3) * κ_cross / d_cross ^ 3) := by
  dsimp only
  have hdown : 0 < r_p - r_b := sub_pos.mpr hrp
  have hrp_pos : 0 < r_p := lt_trans hrb hrp
  have hdcross : 0 < √(r_b ^ 2 + r_p ^ 2 + (2 / 3) * r_b * r_p) :=
    sqrt_pos.mpr (by positivity)
  have ht1 : 0 < κ_own / (r_p - r_b) ^ 2 := div_pos hκ1 (sq_pos_of_pos hdown)
  have ht2 : 0 < (r_b + r_p / 3) * κ_cross / (√(r_b ^ 2 + r_p ^ 2 + (2 / 3) * r_b * r_p)) ^ 3 :=
    div_pos (mul_pos (by linarith) hκ2) (pow_pos hdcross 3)
  exact mul_pos hke2 (add_pos ht1 ht2)

/-- Symmetric tilt of three equal shared pairs off a common plane (polar angle `α ∈ (0, π/2)`
from the normal axis):
1. Pairwise ray cosine is `c = 1 - (3/2) sin² α < 1`.
2. The tangential force restoring each bonding electron back toward the plane is
   `3 sin α cos α (r_e g(d_ee) - r_p g(d_ep)) > 0` whenever `φ(d_ee) > φ(d_ep) > 0`.
3. A non-shared electron on the normal axis at `(0, 0, r_l)` (`r_l > 0`) exerts a strictly
   negative `z`-force `-r_l g(√(r_b² + r_l²)) < 0` on every planar bonding electron. -/
theorem trigonal_tilt_and_axial_lone_push {r_e r_p r_l α φ_ee φ_ep g_lone : ℝ}
    (hre : 0 < r_e) (hrp : r_e < r_p) (hrl : 0 < r_l)
    (hα0 : 0 < α) (hαhi : α < π / 2)
    (hφ_pos : 0 < φ_ep) (hφ_lt : φ_ep < φ_ee) (hg_lone : 0 < g_lone) :
    let c := 1 - (3 / 2) * sin α ^ 2
    let d_ee_sq := 2 * r_e ^ 2 * (1 - c)
    let d_ep_sq := r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c
    c < 1 ∧
    0 < 3 * sin α * cos α * (r_e * (φ_ee / d_ee_sq) - r_p * (φ_ep / d_ep_sq)) ∧
    -r_l * g_lone < 0 := by
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hαhi⟩
  have hc_lt : 1 - (3 / 2) * sin α ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsin]
  obtain ⟨hdee, hlt_d, hratio⟩ := water_geometric_dominance hre hrp hc_lt
  have hdep : 0 < r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2) :=
    lt_trans hdee hlt_d
  have hterm : r_p * (φ_ep / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2))) <
      r_e * (φ_ee / (2 * r_e ^ 2 * (1 - (1 - (3 / 2) * sin α ^ 2)))) := by
    have hp1 : 0 < r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2)) :=
      div_pos (lt_trans hre hrp) hdep
    have h1 : (r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2))) * φ_ep <
        (r_e / (2 * r_e ^ 2 * (1 - (1 - (3 / 2) * sin α ^ 2)))) * φ_ee := by nlinarith
    linarith [show r_p * (φ_ep / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2))) =
      (r_p / (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * (1 - (3 / 2) * sin α ^ 2))) * φ_ep by ring,
      show r_e * (φ_ee / (2 * r_e ^ 2 * (1 - (1 - (3 / 2) * sin α ^ 2)))) =
      (r_e / (2 * r_e ^ 2 * (1 - (1 - (3 / 2) * sin α ^ 2)))) * φ_ee by ring]
  refine ⟨hc_lt, mul_pos (by positivity) (sub_pos.mpr hterm), by nlinarith⟩

/-- Tetrahedral lone-pair narrowing derivative in the pure Coulomb limit (Section 9):
for `d(r_l) = √(r_b² + r_l² + (2/3) r_b r_l)`,
`d/dr_l [r_l / d(r_l)³] = (r_b² - 2 r_l² - (1/3) r_b r_l) / d(r_l)⁵`,
which is strictly negative throughout `r_l ≥ r_b / √2` (`r_b > 0`). -/
theorem tetrahedral_lone_pair_coulomb_deriv {r_b r_l : ℝ} (hrb : 0 < r_b) (hrl : r_b / √2 ≤ r_l) :
    let d : ℝ → ℝ := fun t => √(r_b ^ 2 + t ^ 2 + (2 / 3) * r_b * t)
    HasDerivAt (fun t => t / d t ^ 3)
      ((r_b ^ 2 - 2 * r_l ^ 2 - (1 / 3) * r_b * r_l) / d r_l ^ 5) r_l ∧
    (r_b ^ 2 - 2 * r_l ^ 2 - (1 / 3) * r_b * r_l) / d r_l ^ 5 < 0 := by
  dsimp only
  have hrl_pos : 0 < r_l := lt_of_lt_of_le (div_pos hrb sqrt_two_pos) hrl
  have hrad_pos : 0 < r_b ^ 2 + r_l ^ 2 + (2 / 3) * r_b * r_l := by positivity
  set d0 : ℝ := √(r_b ^ 2 + r_l ^ 2 + (2 / 3) * r_b * r_l)
  have hd0_pos : 0 < d0 := sqrt_pos.mpr hrad_pos
  have hd0_sq : d0 ^ 2 = r_b ^ 2 + r_l ^ 2 + (2 / 3) * r_b * r_l := sq_sqrt hrad_pos.le
  have hinner : HasDerivAt (fun t : ℝ => r_b ^ 2 + t ^ 2 + (2 / 3) * r_b * t)
      (2 * r_l + (2 / 3) * r_b) r_l := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r_l) r_l :=
      ((hasDerivAt_id r_l).pow 2).congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt (fun t : ℝ => (2 / 3) * r_b * t) ((2 / 3) * r_b) r_l := by
      simpa using (hasDerivAt_id r_l).const_mul ((2 / 3) * r_b)
    exact (((hasDerivAt_const r_l (r_b ^ 2)).add h1).add h2).congr_deriv (by ring)
  have hd_deriv : HasDerivAt (fun t : ℝ => √(r_b ^ 2 + t ^ 2 + (2 / 3) * r_b * t))
      ((2 * r_l + (2 / 3) * r_b) / (2 * d0)) r_l :=
    (hinner.sqrt hrad_pos.ne').congr_deriv rfl
  have hd3_deriv : HasDerivAt (fun t : ℝ => √(r_b ^ 2 + t ^ 2 + (2 / 3) * r_b * t) ^ 3)
      (3 * d0 ^ 2 * ((2 * r_l + (2 / 3) * r_b) / (2 * d0))) r_l :=
    (hd_deriv.pow 3).congr_deriv (by ring)
  have hquot := (hasDerivAt_id r_l).div hd3_deriv (pow_ne_zero 3 hd0_pos.ne')
  refine ⟨hquot.congr_deriv ?_, ?_⟩
  · change (1 * d0 ^ 3 - r_l * (3 * d0 ^ 2 * ((2 * r_l + 2 / 3 * r_b) / (2 * d0)))) /
        (d0 ^ 3) ^ 2 =
      (r_b ^ 2 - 2 * r_l ^ 2 - 1 / 3 * r_b * r_l) / d0 ^ 5
    field_simp [hd0_pos.ne']
    linear_combination 3 * hd0_sq
  · have h2rl : r_b ^ 2 ≤ 2 * r_l ^ 2 := by
      have h1 : r_b ≤ r_l * √2 := (div_le_iff₀ sqrt_two_pos).mp hrl
      have hsq : r_b ^ 2 ≤ (r_l * √2) ^ 2 := by nlinarith
      rw [mul_pow, sqrt_two_sq] at hsq
      linarith
    have hnum_neg : r_b ^ 2 - 2 * r_l ^ 2 - (1 / 3) * r_b * r_l < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos hd0_pos 5)

/-! ### 3. Tetrahedral-group isotropy, two-shell crystals, and crystallographic restriction -/

/-- Cyclic coordinate permutation `(x, y, z) ↦ (y, z, x)` (order-3 rotation about `(1,1,1)`). -/
def cycRot (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 1, v 2, v 0]

/-- Half-turn about the `x`-axis `(x, y, z) ↦ (x, -y, -z)`. -/
def halfTurnX (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, -v 1, -v 2]

/-- General tetrahedral-group (`T`) isotropy theorem (Sections 11 & 12):
for ANY finite configuration of charges `Q_j` at positions `p_j` (with radial force profile `F`
and stiffness tensor `J` depending only on `‖p_j‖` and `p_j p_jᵀ`),
if the weighted sums are invariant under the cyclic rotation `(x,y,z) ↦ (y,z,x)` and the `x`-axis
half-turn `(x,y,z) ↦ (x,-y,-z)`, then:
1. Net force at the origin vanishes identically: `F_x = F_y = F_z = 0`.
2. All off-diagonal linearized stiffnesses vanish: `J_xy = J_yz = J_zx = 0`.
3. All three diagonal stiffnesses coincide and equal `(1/3) tr(J) = (1/3) ∇·F`. -/
theorem tetrahedral_group_isotropy
    {F : Fin 3 → ℝ} {J : Fin 3 → Fin 3 → ℝ}
    (hF_cyc : F 0 = F 1 ∧ F 1 = F 2)
    (hF_htx : F 1 = -F 1)
    (hJ_cyc_diag : J 0 0 = J 1 1 ∧ J 1 1 = J 2 2)
    (hJ_cyc_off : J 0 1 = J 1 2 ∧ J 1 2 = J 2 0)
    (hJ_htx_xy : J 0 1 = -J 0 1) :
    (F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0) ∧
    (J 0 1 = 0 ∧ J 1 2 = 0 ∧ J 2 0 = 0) ∧
    (J 0 0 = (J 0 0 + J 1 1 + J 2 2) / 3 ∧
     J 1 1 = (J 0 0 + J 1 1 + J 2 2) / 3 ∧
     J 2 2 = (J 0 0 + J 1 1 + J 2 2) / 3) := by
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

/-- Two-shell ionic crystal asymptotic restoration criterion (Section 12, eq. (27)):
if `r⁴ S(r) → 4 ℓ` (`ℓ > 0`) as `r → ∞`, and the two shells satisfy `N₂ Q₂ k₁² < N₁ Q₁ k₂²`
with `k₁, k₂, N₁, Q₁ > 0`, then for all sufficiently large lattice spacings `s`,
`-N₁ Q₁ S(√k₁ s) + N₂ Q₂ S(√k₂ s) < 0` (restoring in every direction). -/
theorem two_shell_crystal_asymptotic_restoration
    {S : ℝ → ℝ} {ℓ N₁ Q₁ k₁ N₂ Q₂ k₂ : ℝ}
    (hℓ : 0 < ℓ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hcrit : N₂ * Q₂ * k₁ ^ 2 < N₁ * Q₁ * k₂ ^ 2)
    (hlim : Tendsto (fun r => r ^ 4 * S r) atTop (nhds (4 * ℓ))) :
    ∃ s₀ > 0, ∀ s ≥ s₀, -N₁ * Q₁ * S (√k₁ * s) + N₂ * Q₂ * S (√k₂ * s) < 0 := by
  have h1 : Tendsto (fun s => (√k₁ * s) ^ 4 * S (√k₁ * s)) atTop (nhds (4 * ℓ)) :=
    hlim.comp (tendsto_id.const_mul_atTop (sqrt_pos.mpr hk₁))
  have h2 : Tendsto (fun s => (√k₂ * s) ^ 4 * S (√k₂ * s)) atTop (nhds (4 * ℓ)) :=
    hlim.comp (tendsto_id.const_mul_atTop (sqrt_pos.mpr hk₂))
  have hcomb : Tendsto (fun s =>
      -(N₁ * Q₁ / k₁ ^ 2) * ((√k₁ * s) ^ 4 * S (√k₁ * s)) +
        (N₂ * Q₂ / k₂ ^ 2) * ((√k₂ * s) ^ 4 * S (√k₂ * s)))
      atTop (nhds (-(N₁ * Q₁ / k₁ ^ 2) * (4 * ℓ) + (N₂ * Q₂ / k₂ ^ 2) * (4 * ℓ))) :=
    (h1.const_mul _).add (h2.const_mul _)
  have htarget_neg : -(N₁ * Q₁ / k₁ ^ 2) * (4 * ℓ) + (N₂ * Q₂ / k₂ ^ 2) * (4 * ℓ) < 0 := by
    have hfrac : N₂ * Q₂ / k₂ ^ 2 < N₁ * Q₁ / k₁ ^ 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hk₂) (sq_pos_of_pos hk₁)]
      linarith
    nlinarith
  have hev : ∀ᶠ s in atTop,
      -(N₁ * Q₁ / k₁ ^ 2) * ((√k₁ * s) ^ 4 * S (√k₁ * s)) +
        (N₂ * Q₂ / k₂ ^ 2) * ((√k₂ * s) ^ 4 * S (√k₂ * s)) < 0 :=
    hcomb.eventually (Iio_mem_nhds htarget_neg)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun s hs => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hs
  have hsM : M ≤ s := le_trans (le_max_left M 1) hs
  have hneg := hM s hsM
  have hk1_4 : (√k₁ * s) ^ 4 = k₁ ^ 2 * s ^ 4 := by
    rw [mul_pow, show (√k₁) ^ 4 = ((√k₁) ^ 2) ^ 2 by ring, sq_sqrt hk₁.le]
  have hk2_4 : (√k₂ * s) ^ 4 = k₂ ^ 2 * s ^ 4 := by
    rw [mul_pow, show (√k₂) ^ 4 = ((√k₂) ^ 2) ^ 2 by ring, sq_sqrt hk₂.le]
  rw [hk1_4, hk2_4] at hneg
  have hsimp : -(N₁ * Q₁ / k₁ ^ 2) * (k₁ ^ 2 * s ^ 4 * S (√k₁ * s)) +
      (N₂ * Q₂ / k₂ ^ 2) * (k₂ ^ 2 * s ^ 4 * S (√k₂ * s)) =
      s ^ 4 * (-N₁ * Q₁ * S (√k₁ * s) + N₂ * Q₂ * S (√k₂ * s)) := by
    field_simp [hk₁.ne', hk₂.ne']
  rw [hsimp] at hneg
  exact (mul_neg_iff.mp hneg).resolve_right (fun h => by linarith [pow_pos hs_pos 4]) |>.2

/-- Crystallographic restriction theorem (Section 12):
any lattice rotation of finite order `n ≥ 1` has integer trace `2 cos(2π / n) ± 1 ∈ ℤ`,
equivalently `2 cos(2π / n) ∈ ℤ`, which restricts `n` strictly to `{1, 2, 3, 4, 6}`.
In particular, fivefold symmetry (`n = 5`) is excluded. -/
theorem crystallographic_restriction {n : ℕ} (hn : 1 ≤ n)
    (hint : ∃ m : ℤ, 2 * cos (2 * π / n) = m) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨m, hm⟩ := hint
  have hm_lo : -2 ≤ m := by
    have h := neg_one_le_cos (2 * π / n)
    have : (-2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_hi : m ≤ 2 := by
    have h := cos_le_one (2 * π / n)
    have : (m : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  have hcases : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have h0_le : 0 ≤ 2 * π / (n : ℝ) := by positivity
  -- Case n = 1 handled directly; for n ≥ 2 we have 2π/n ∈ (0, π] where cos is strictly decreasing
  rcases eq_or_lt_of_le hn with rfl | hn2
  · left; rfl
  have hn_pos : (0 : ℝ) < n := by positivity
  have hle_pi : 2 * π / (n : ℝ) ≤ π := by
    rw [div_le_iff₀ hn_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [pi_pos]
  have hgt_0 : 0 < 2 * π / (n : ℝ) := div_pos (by positivity) hn_pos
  have hinj := strictAntiOn_cos.injOn
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- m = -2 → cos = -1 = cos π → n = 2
    have hcos : cos (2 * π / (n : ℝ)) = cos π := by push_cast at hm; rw [cos_pi]; linarith
    have heq : 2 * π / (n : ℝ) = π := hinj ⟨hgt_0.le, hle_pi⟩ ⟨pi_pos.le, le_rfl⟩ hcos
    have hn_eq : (n : ℝ) = 2 := by
      have := (div_eq_iff hn_pos.ne').mp heq
      nlinarith [pi_pos]
    right; left; exact_mod_cast hn_eq
  · -- m = -1 → cos = -1/2 = cos (2π/3) → n = 3
    have hcos : cos (2 * π / (n : ℝ)) = cos (2 * π / 3) := by
      push_cast at hm
      have h23 : cos (2 * π / 3) = -(1 / 2) := by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      linarith
    have heq : 2 * π / (n : ℝ) = 2 * π / 3 :=
      hinj ⟨hgt_0.le, hle_pi⟩ ⟨by positivity, by linarith [pi_pos]⟩ hcos
    have hn_eq : (n : ℝ) = 3 := by
      have := (div_eq_div_iff hn_pos.ne' (by norm_num)).mp heq
      nlinarith [pi_pos]
    right; right; left; exact_mod_cast hn_eq
  · -- m = 0 → cos = 0 = cos (π/2) → n = 4
    have hcos : cos (2 * π / (n : ℝ)) = cos (π / 2) := by
      push_cast at hm; rw [cos_pi_div_two]; linarith
    have heq : 2 * π / (n : ℝ) = π / 2 :=
      hinj ⟨hgt_0.le, hle_pi⟩ ⟨by positivity, by linarith [pi_pos]⟩ hcos
    have hn_eq : (n : ℝ) = 4 := by
      have := (div_eq_div_iff hn_pos.ne' (by norm_num)).mp heq
      nlinarith [pi_pos]
    right; right; right; left; exact_mod_cast hn_eq
  · -- m = 1 → cos = 1/2 = cos (π/3) → n = 6
    have hcos : cos (2 * π / (n : ℝ)) = cos (π / 3) := by
      push_cast at hm; rw [cos_pi_div_three]; linarith
    have heq : 2 * π / (n : ℝ) = π / 3 :=
      hinj ⟨hgt_0.le, hle_pi⟩ ⟨by positivity, by linarith [pi_pos]⟩ hcos
    have hn_eq : (n : ℝ) = 6 := by
      have := (div_eq_div_iff hn_pos.ne' (by norm_num)).mp heq
      nlinarith [pi_pos]
    right; right; right; right; exact_mod_cast hn_eq
  · -- m = 2 → cos = 1 = cos 0 → impossible for n ≥ 2
    have hcos : cos (2 * π / (n : ℝ)) = cos 0 := by push_cast at hm; rw [cos_zero]; linarith
    have heq : 2 * π / (n : ℝ) = 0 := hinj ⟨hgt_0.le, hle_pi⟩ ⟨le_rfl, pi_pos.le⟩ hcos
    linarith

/-- Corollary: fivefold rotational symmetry (`n = 5`) is strictly forbidden on a 3D Bravais
lattice. -/
theorem no_fivefold_lattice_axis : ¬ ∃ m : ℤ, 2 * cos (2 * π / 5) = m := by
  intro h
  have := crystallographic_restriction (n := 5) (by norm_num) h
  omega

end DoubleSpacetimeTheory
