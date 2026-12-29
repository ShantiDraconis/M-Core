import Mathlib

namespace ATK.RotationDissipation

theorem skew_cancel (x y w : ℝ) : x * (-w*y) + y*(w*x) = 0 := by ring

theorem energy_derivative (x y a w : ℝ) :
    2*x*(-a*x-w*y)+2*y*(w*x-a*y) = -2*a*(x^2+y^2) := by ring

theorem energy_nonincrease (x y a w : ℝ) (ha : 0 ≤ a) :
    2*x*(-a*x-w*y)+2*y*(w*x-a*y) ≤ 0 := by
  rw [energy_derivative]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (sq_nonneg x) (sq_nonneg y))

theorem discrete_energy (x y a w : ℝ) :
    (a*x-w*y)^2+(w*x+a*y)^2 = (a^2+w^2)*(x^2+y^2) := by ring

theorem discrete_nonincrease (x y a w : ℝ) (h : a^2+w^2 ≤ 1) :
    (a*x-w*y)^2+(w*x+a*y)^2 ≤ x^2+y^2 := by
  rw [discrete_energy]
  calc
    (a^2+w^2)*(x^2+y^2) ≤ 1*(x^2+y^2) := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg x) (sq_nonneg y))
    _ = _ := one_mul _

end ATK.RotationDissipation
#print axioms ATK.RotationDissipation.skew_cancel
#print axioms ATK.RotationDissipation.energy_derivative
#print axioms ATK.RotationDissipation.energy_nonincrease
#print axioms ATK.RotationDissipation.discrete_energy
#print axioms ATK.RotationDissipation.discrete_nonincrease
