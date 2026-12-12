import Mathlib
namespace ATK.Integrated
theorem implication_comp {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R := g ∘ f
theorem exclusion {P Q : Prop} (h : P → Q → False) (q : Q) : ¬ P := fun p => h p q
end ATK.Integrated
#print axioms ATK.Integrated.implication_comp
#print axioms ATK.Integrated.exclusion
