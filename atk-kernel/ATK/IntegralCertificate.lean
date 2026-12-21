import ATK.NormalizedWitness
namespace ATK.IntegralCertificate
structure Certificate (S : Prop) (P : Fin 7 → Prop) : Prop where
  structural : S
  terminal : ∀ i, P i
theorem exact (S : Prop) (P : Fin 7 → Prop) :
    Certificate S P ↔ S ∧ (∀ i, P i) :=
  ⟨fun c => ⟨c.structural,c.terminal⟩, fun h => ⟨h.1,h.2⟩⟩
theorem obstruction {S : Prop} {P : Fin 7 → Prop} (i : Fin 7)
    (h : ¬ P i) : ¬ Certificate S P :=
  fun c => h (c.terminal i)
theorem structural_not_sufficient :
    ¬ (∀ (S : Prop) (P : Fin 7 → Prop), S → Certificate S P) :=
  fun h => (h True (fun _ => False) trivial).terminal 0
#print axioms exact
#print axioms obstruction
#print axioms structural_not_sufficient
end ATK.IntegralCertificate
