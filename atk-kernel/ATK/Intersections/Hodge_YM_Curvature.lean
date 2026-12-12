import Mathlib
namespace ATK.Intersections.HodgeYM
theorem kernel_transport {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C) (x : A)
    (h : f x = 0) : g (f x) = 0 := by rw [h, map_zero]
end ATK.Intersections.HodgeYM
#print axioms ATK.Intersections.HodgeYM.kernel_transport
