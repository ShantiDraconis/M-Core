import ATK.MultiscaleSpectralTangent20261230
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace ATK.MultiscaleSpectralExactExample
open ATK.MultiscaleSpectralTangent

def scales (j : Fin 2) : ℝ := if j.val = 0 then 4 else 3
def exponents (j : Fin 2) : ℕ := if j.val = 0 then 2 else 3

theorem exact_stationary : slope Finset.univ scales exponents (5/12) = 7 := by
  norm_num [slope, Fin.sum_univ_two, scales, exponents]

theorem exact_maximum_value :
    residual Finset.univ scales exponents 7 (5/12) = 81 * Real.exp (-(35/12)) := by
  norm_num [ATK.MultiscaleSpectralTangent.residual,Fin.prod_univ_two, scales, exponents]

theorem exact_global_bound (t : ℝ) (ht : 0≤t) :
    residual Finset.univ scales exponents 7 t ≤ 81 * Real.exp (-(35/12)) := by
  rw [←exact_maximum_value]
  exact maximum_of_stationary Finset.univ scales exponents 7
    (fun j _ => by unfold scales; split <;> norm_num) (by norm_num) exact_stationary t ht

theorem stationary_polynomial_factorization (t : ℝ) :
    7*(1+4*t)*(1+3*t)-8*(1+3*t)-9*(1+4*t) =
      (12*t-5)*(7*t+2) := by ring

theorem stationary_roots (t : ℝ) :
    (12*t-5)*(7*t+2) = 0 ↔ t=5/12 ∨ t= -(2/7) := by
  rw [mul_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|rfl) <;> norm_num

#print axioms exact_stationary
#print axioms exact_maximum_value
#print axioms exact_global_bound
#print axioms stationary_polynomial_factorization
#print axioms stationary_roots
end ATK.MultiscaleSpectralExactExample
