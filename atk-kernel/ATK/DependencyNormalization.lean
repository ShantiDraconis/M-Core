import ATK.FrontierComposition
namespace ATK.DependencyNormalization
theorem substitute {A B P : Prop} (f : A → P) (g : B → A) : B → P :=
  fun b => f (g b)
theorem eliminate {A P : Prop} (f : A → P) (a : A) : P := f a
theorem conservative_iff (A : Prop) : (∀ P : Prop, (A → P) → P) ↔ A :=
  ⟨fun h => h A id, fun a _ f => f a⟩
theorem local_normalization {A P : Prop} :
    ((A → P) → P) ↔ (A ∨ P) := by
  classical
  constructor
  · intro h
    by_cases a : A
    · exact Or.inl a
    · exact Or.inr (h (fun x => False.elim (a x)))
  · intro h f
    exact h.elim f id
theorem obstruction {A P : Prop} (f : A → P) (h : ¬ P) : ¬ A :=
  fun a => h (f a)
#print axioms substitute
#print axioms eliminate
#print axioms conservative_iff
#print axioms local_normalization
#print axioms obstruction
end ATK.DependencyNormalization
