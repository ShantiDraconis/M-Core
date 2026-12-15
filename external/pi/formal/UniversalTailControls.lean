import Mathlib
namespace UniversalTailControls
theorem pair_cancel (a : ℤ) : a + (-a) = 0 := by ring
theorem centered_three : (4 : ℤ) + (-2) + (-2) = 0 := by norm_num
theorem energy_split (a b : ℝ) : (a+b)^2+(a-b)^2=2*(a^2+b^2) := by ring
theorem normalized_return (S R N t : ℝ) :
 N*(S+R)^2 < (N+t)*S^2 ↔ N*(2*S*R+R^2)<t*S^2 := by
 constructor <;> intro h <;> nlinarith
theorem transport (a b : ℝ) : |a+b| ≤ |a|+|b| := abs_add _ _
end UniversalTailControls
