import Mathlib
namespace ATK.Intersections.BealBSD
theorem discriminant_factors (a b c : ℤ) (h : a+b=c) :
    16 * a^2 * b^2 * (a+b)^2 = 16 * a^2 * b^2 * c^2 := by rw [h]
end ATK.Intersections.BealBSD
#print axioms ATK.Intersections.BealBSD.discriminant_factors
