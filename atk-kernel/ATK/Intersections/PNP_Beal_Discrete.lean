import Mathlib
namespace ATK.Intersections.PNPBeal
theorem exclusion_transport {A B : Type*} (f : A → B) (P : A → Prop)
    (Q : B → Prop) (h : ∀ a, P a → Q (f a)) (hz : ∀ b, ¬ Q b) :
    ∀ a, ¬ P a := fun a ha => hz (f a) (h a ha)
end ATK.Intersections.PNPBeal
#print axioms ATK.Intersections.PNPBeal.exclusion_transport
