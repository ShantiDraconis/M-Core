import Mathlib
namespace ATK.ZeroClasses.NewmanSeparatedBound

theorem product_ge_average (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a+b)/2 ≤ a*b := by
  have h₁ : a ≤ a*b := by nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b-1 by linarith)]
  have h₂ : b ≤ a*b := by nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ a-1 by linarith)]
  linarith

theorem separated_decay (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-(c*a*b)) ≤ Real.exp (-(c*a/2)) * Real.exp (-(c*b/2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (product_ge_average a b ha hb) hc
  nlinarith

end ATK.ZeroClasses.NewmanSeparatedBound
#print axioms ATK.ZeroClasses.NewmanSeparatedBound.product_ge_average
#print axioms ATK.ZeroClasses.NewmanSeparatedBound.separated_decay
