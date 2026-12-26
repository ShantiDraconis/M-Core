import Mathlib

namespace ATK.ZeroClasses.NewmanSeriesBound

theorem gaussian_domination (k u : ℝ) (hk : 1 ≤ k) (hu : 0 ≤ u) :
    Real.exp (-(Real.pi * k^2 * Real.exp (4*u))) ≤
      Real.exp (-(Real.pi * k^2)) := by
  apply Real.exp_le_exp.mpr
  have he : 1 ≤ Real.exp (4*u) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp : 0 ≤ Real.pi * k^2 := by positivity
  have h := mul_le_mul_of_nonneg_left he hp
  linarith

theorem gaussian_linear_domination (k : ℝ) (hk : 1 ≤ k) :
    Real.exp (-(Real.pi * k^2)) ≤ Real.exp (-k) := by
  apply Real.exp_le_exp.mpr
  have hk0 : 0 ≤ k := by linarith
  have hk2 : k ≤ k^2 := by nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h := mul_le_mul_of_nonneg_right hp (sq_nonneg k)
  nlinarith

end ATK.ZeroClasses.NewmanSeriesBound

#print axioms ATK.ZeroClasses.NewmanSeriesBound.gaussian_domination
#print axioms ATK.ZeroClasses.NewmanSeriesBound.gaussian_linear_domination
