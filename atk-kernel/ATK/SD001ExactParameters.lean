import Mathlib
namespace SD001ExactParameters
def residual (x : ℚ) : ℚ := x^2 / (1+x^2)
theorem denominator_positive (x : ℚ) : 0 < 1+x^2 := by positivity
theorem zero_iff (x : ℚ) : residual x = 0 ↔ x = 0 := by
  unfold residual
  have h : 1+x^2 ≠ 0 := (denominator_positive x).ne'
  simp [div_eq_zero_iff, h]
theorem nonzero_preserved (x : ℚ) : residual x ≠ 0 ↔ x ≠ 0 :=
  not_congr (zero_iff x)
theorem no_uniform_positive_gap (d : ℚ) (hd : 0 < d) :
    ∃ x : ℚ, 0 < x ∧ x < d := by
  exact ⟨d/2, by linarith, by linarith⟩
end SD001ExactParameters
#print axioms SD001ExactParameters.denominator_positive
#print axioms SD001ExactParameters.zero_iff
#print axioms SD001ExactParameters.nonzero_preserved
#print axioms SD001ExactParameters.no_uniform_positive_gap
