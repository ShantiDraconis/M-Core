import ATK.MCNFFalta

namespace ATK.MCNF

/-- Exact elimination with a nonzero determinant. -/
theorem recover_two_parameters {a b c d e f x y : ℝ}
    (hdet : a*d-b*c ≠ 0) (h1 : a*x+b*y=e) (h2 : c*x+d*y=f) :
    x=(d*e-b*f)/(a*d-b*c) ∧ y=(a*f-c*e)/(a*d-b*c) := by
  constructor
  · apply (eq_div_iff hdet).mpr
    linear_combination d*h1-b*h2
  · apply (eq_div_iff hdet).mpr
    linear_combination a*h2-c*h1

/-- Exact algebraic minimum used by the finite-cell RH estimate.
This is not the integral estimate itself and does not assert DN tends to zero. -/
theorem residual_minimum (x w : ℝ) (hw : 0 ≤ w) :
    w/(1+w) ≤ x^2+w*(1-x)^2 := by
  have hpos : 0 < 1+w := by linarith
  apply (div_le_iff₀ hpos).mpr
  calc
    w ≤ w + ((1+w)*x-w)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (x^2+w*(1-x)^2)*(1+w) := by ring

/-- Integral lower bound once the actual tail and cell inequalities are proved. -/
theorem finite_cell_residual {D s w : ℝ} (hw : 0 ≤ w)
    (hD : s^2+w*(max 0 (1-|s|))^2 ≤ D) :
    w/(1+w) ≤ D := by
  have hpos : 0 < 1+w := by linarith
  by_cases hs : |s| ≤ 1
  · have hm : max 0 (1-|s|) = 1-|s| := max_eq_right (by linarith)
    rw [hm] at hD
    have hsq : |s|^2=s^2 := sq_abs s
    have h := residual_minimum |s| w hw
    rw [hsq] at h
    exact le_trans h hD
  · have hm : max 0 (1-|s|) = 0 := max_eq_left (by linarith [lt_of_not_ge hs])
    rw [hm] at hD
    have ha : 1 < |s| := lt_of_not_ge hs
    have hsq : |s|^2=s^2 := sq_abs s
    have h1 : 1 ≤ s^2 := by
      nlinarith [abs_nonneg s]
    have hw1 : w/(1+w) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith

end ATK.MCNF

#print axioms ATK.MCNF.recover_two_parameters
#print axioms ATK.MCNF.residual_minimum
#print axioms ATK.MCNF.finite_cell_residual
