import ATK.BaseRiemannXi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ATK.GridZetaAnchorRepair
open Complex

/-- Correct actual Mathlib zeta anchoring: the indexing starts at 1, not 0. -/
theorem actual_trivial_zero_iff (k : ℕ) :
    riemannZeta (-2 * (k : ℂ)) = 0 ↔ k ≠ 0 := by
  cases k with
  | zero => simp [riemannZeta_zero]
  | succ n =>
    constructor
    · intro _; omega
    · intro _; simpa only [Nat.cast_succ] using riemannZeta_neg_two_mul_nat_add_one n

/-- An entire, nonzero countermodel to inferring critical-line location
from trivial anchors alone. This function is not the zeta function. -/
noncomputable def anchoredCountermodel (s : ℂ) : ℂ :=
  Complex.sin ((Real.pi : ℂ) * s / 2) * (s - (1/3 : ℂ))

theorem anchoredCountermodel_anchors (n : ℕ) :
    anchoredCountermodel (-2 * (n : ℂ)) = 0 := by
  unfold anchoredCountermodel
  have h : (Real.pi : ℂ) * (-2 * (n : ℂ)) / 2 = -((n : ℂ) * Real.pi) := by ring
  rw [h, Complex.sin_neg, Complex.sin_nat_mul_pi]
  simp

theorem anchoredCountermodel_entire : Differentiable ℂ anchoredCountermodel := by
  unfold anchoredCountermodel
  fun_prop

theorem anchoredCountermodel_nonzero : anchoredCountermodel 1 ≠ 0 := by
  unfold anchoredCountermodel
  rw [mul_one, Complex.sin_pi_div_two]
  norm_num

theorem anchoredCountermodel_bad_zero :
    ∃ s : ℂ, anchoredCountermodel s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ s.re ≠ 1/2 := by
  refine ⟨(1/3 : ℂ), ?_, ?_, ?_, ?_⟩
  · simp [anchoredCountermodel]
  all_goals norm_num [Complex.div_re]

/-- The original constant-zero potential is not strictly convex with any
positive coefficient. This is an actual contradiction, not a proof of RH. -/
theorem zero_potential_not_strict :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → (0 : ℝ) ≥ 0 + c * ε^2 := by
  rintro ⟨c,hc,h⟩
  have h1 := h 1 (by norm_num)
  norm_num at h1
  linarith

/-- A correct grid energy may have any genuine horizontal potential. Its
critical-line minimum plus the collision cost forces a quantitative penalty. -/
noncomputable def GridEnergy (V : ℂ → ℝ) (lam : ℝ) (s : ℂ) : ℝ :=
  V s + lam * (s.re - 1/2)^2

noncomputable def central (s : ℂ) : ℂ := ⟨1/2, s.im⟩

theorem horizontal_penalty (V : ℂ → ℝ) (lam : ℝ) (s : ℂ)
    (hv : V (central s) ≤ V s) :
    lam * (s.re - 1/2)^2 ≤ GridEnergy V lam s - GridEnergy V lam (central s) := by
  simp [GridEnergy, central]
  unfold central at hv
  linarith

theorem minimizer_on_line (V : ℂ → ℝ) {lam : ℝ} (hl : 0 < lam) (s : ℂ)
    (hv : V (central s) ≤ V s)
    (hmin : GridEnergy V lam s ≤ GridEnergy V lam (central s)) :
    s.re = 1/2 := by
  have h := horizontal_penalty V lam s hv
  by_contra hn
  have hp : 0 < lam * (s.re - 1/2)^2 := mul_pos hl (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith

/-- A uniform sequence of arbitrarily small upper errors on every genuine ξ
zero suffices; the inequality in the old reduction pointed the wrong way.
The error estimate is still a mathematical obligation, not presumed. -/
theorem rh_of_arbitrarily_small_grid_error
    (V : ℂ → ℝ) {lam : ℝ} (hl : 0 < lam)
    (hv : ∀ s, ATK.BaseRiemannXi.riemannXi s = 0 → V (central s) ≤ V s)
    (he : ∀ s, ATK.BaseRiemannXi.riemannXi s = 0 → ∀ ε : ℝ, 0 < ε →
      GridEnergy V lam s ≤ GridEnergy V lam (central s) + ε) :
    RiemannHypothesis := by
  apply ATK.BaseRiemannXi.riemannHypothesis_iff_xi.mpr
  intro s hs
  apply minimizer_on_line V hl s (hv s hs)
  by_contra hn
  have hp : 0 < GridEnergy V lam s - GridEnergy V lam (central s) := sub_pos.mpr (lt_of_not_ge hn)
  have h := he s hs _ (half_pos hp)
  linarith

end ATK.GridZetaAnchorRepair

#print axioms ATK.GridZetaAnchorRepair.actual_trivial_zero_iff
#print axioms ATK.GridZetaAnchorRepair.anchoredCountermodel_anchors
#print axioms ATK.GridZetaAnchorRepair.anchoredCountermodel_entire
#print axioms ATK.GridZetaAnchorRepair.anchoredCountermodel_nonzero
#print axioms ATK.GridZetaAnchorRepair.anchoredCountermodel_bad_zero
#print axioms ATK.GridZetaAnchorRepair.zero_potential_not_strict
#print axioms ATK.GridZetaAnchorRepair.horizontal_penalty
#print axioms ATK.GridZetaAnchorRepair.minimizer_on_line
#print axioms ATK.GridZetaAnchorRepair.rh_of_arbitrarily_small_grid_error
