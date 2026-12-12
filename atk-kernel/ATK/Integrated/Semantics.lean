import ATK.Integrated.Operators
namespace ATK.Integrated
theorem incompatible_positive {P : Prop} (p : P) (n : ¬ P) : False := n p
theorem equivalence_sound {P Q : Prop} (h : P ↔ Q) : Nonempty (EvidenceClass P) ∧ (P → Q) ∧ (Q → P) :=
  ⟨⟨.unknown⟩,h.mp,h.mpr⟩
end ATK.Integrated
#print axioms ATK.Integrated.incompatible_positive
#print axioms ATK.Integrated.equivalence_sound
