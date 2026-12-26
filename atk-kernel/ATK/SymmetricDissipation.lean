import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATK.SymmetricDissipation
theorem lower (d e : ℝ) (he : 0 < e) (h : e ≤ d) :
    (d-e)/d ≤ 2*(d-e)/(d+e) := by
  have hd : 0 < d := lt_of_lt_of_le he h
  apply (div_le_div_iff₀ hd (by linarith : 0 < d+e)).2
  nlinarith [sq_nonneg (d-e)]
theorem upper (d e : ℝ) (he : 0 < e) (h : e ≤ d) :
    2*(d-e)/(d+e) ≤ (d-e)/e := by
  apply (div_le_div_iff₀ (by linarith : 0 < d+e) he).2
  nlinarith [sq_nonneg (d-e)]
theorem reconstruction (d e : ℝ) (he : 0 < e) (h : e ≤ d) :
    e * (2 + 2*(d-e)/(d+e)) = d * (2 - 2*(d-e)/(d+e)) := by
  have hn : d+e ≠ 0 := by linarith
  field_simp [hn] <;> ring
end ATK.SymmetricDissipation
#print axioms ATK.SymmetricDissipation.lower
#print axioms ATK.SymmetricDissipation.upper
#print axioms ATK.SymmetricDissipation.reconstruction
