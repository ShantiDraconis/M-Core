import ATK.DependencyNormalization
namespace ATK.NormalizedWitness
def build {I : Type} {V : I → Prop} (i : I) {A : Prop}
    (route : A → V i) (evidence : A) : { j : I // V j } :=
  ⟨i, route evidence⟩
def alternatives {I : Type} {V : I → Prop} (i : I) {A B : Prop}
    (f : A → V i) (g : B → V i) (h : A ∨ B) : { j : I // V j } :=
  ⟨i, h.elim f g⟩
theorem existence_exact {I : Type} (V : I → Prop) :
    Nonempty { i : I // V i } ↔ ∃ i, V i := by
  constructor
  · rintro ⟨⟨i,h⟩⟩
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨i,h⟩⟩
#print axioms build
#print axioms alternatives
#print axioms existence_exact
end ATK.NormalizedWitness
