import Mathlib
theorem cancellation_final (a b : ℝ) (h : a - b = 0) : a = b := by
  exact sub_eq_zero.mp h
#print axioms cancellation_final
