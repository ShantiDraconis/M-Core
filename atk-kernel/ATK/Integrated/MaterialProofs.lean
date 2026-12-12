import ATK.Integrated.Connections
namespace ATK.Integrated
theorem material_compose {P Q R : Prop} (p : P) (q : Q) (f : P ∧ Q → R) : R := f ⟨p,q⟩
theorem material_exclude {P Q : Prop} (q : Q) (f : P ∧ Q → False) : ¬ P := fun p => f ⟨p,q⟩
end ATK.Integrated
#print axioms ATK.Integrated.material_compose
#print axioms ATK.Integrated.material_exclude
