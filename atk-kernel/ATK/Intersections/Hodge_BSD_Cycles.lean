import Mathlib
namespace ATK.Intersections.HodgeBSD
theorem image_transport {A B C : Type*} (f : A → B) (e : B ≃ C) :
    Set.range (e ∘ f) = e '' Set.range f := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨f a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
end ATK.Intersections.HodgeBSD
#print axioms ATK.Intersections.HodgeBSD.image_transport
