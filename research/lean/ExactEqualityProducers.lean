universe u
namespace ShantiDraconis.ExactEquality

theorem reflexive {α : Sort u} (a : α) : a = a := rfl

theorem symmetric {α : Sort u} (a b : α)
    (h : a = b) : b = a := Eq.symm h

theorem transitive {α : Sort u} (a b c : α)
    (h₁ : a = b) (h₂ : b = c) : a = c := Eq.trans h₁ h₂

theorem self_implication {α : Sort u} (a : α) : a = a → a = a :=
  fun _ => rfl

theorem self_double_implication {α : Sort u} (a : α) :
    a = a → a = a → a = a := fun _ _ => rfl

#print axioms reflexive
#print axioms symmetric
#print axioms transitive
#print axioms self_implication
#print axioms self_double_implication

end ShantiDraconis.ExactEquality
