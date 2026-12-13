import Mathlib

namespace SD001Zero

theorem vector_sum : (1+1+0+1+2+2+0+0 : Nat) = 7 := by decide
theorem vector_energy : (1^2+1^2+0^2+1^2+2^2+2^2+0^2+0^2 : Nat) = 11 := by decide
theorem transport_zero (d c : ℝ) (h : 0 ≤ d) (h' : d ≤ c * 0) : d = 0 := by linarith
theorem discrete_zero (a b : ℤ) (h : (a-b)^2 < 1) : a = b := by
  by_contra hn
  have hh : a-b ≠ 0 := sub_ne_zero.mpr hn
  have hp : 0 < (a-b)^2 := sq_pos_of_ne_zero hh
  omega
theorem symmetric_bound (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x / (1+x^2) ∧ x / (1+x^2) ≤ 1/2 := by
  have hd : 0 < 1+x^2 := by positivity
  constructor
  · exact div_nonneg hx hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (x-1)]
theorem branch_identity (x : ℝ) : (x/(1+x^2))^2 = (x^2/(1+x^2))*(1-x^2/(1+x^2)) := by
  have hd : 1+x^2 ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms vector_sum
#print axioms vector_energy
#print axioms transport_zero
#print axioms discrete_zero
#print axioms symmetric_bound
#print axioms branch_identity
end SD001Zero
