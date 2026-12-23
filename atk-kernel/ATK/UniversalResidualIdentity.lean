namespace Shanti.UniversalResidualIdentity

theorem fusion {I X : Type} (A B : I → X → Prop) (x : X) :
    (¬ (∃ i, A i x ∨ B i x)) ↔
      (∀ i, ¬ A i x ∧ ¬ B i x) :=
  ⟨fun h i => ⟨fun a => h ⟨i, Or.inl a⟩,
                 fun b => h ⟨i, Or.inr b⟩⟩,
   fun h e => Exists.elim e (fun i hi => hi.elim (h i).1 (h i).2)⟩

theorem antitone {I J X : Type} (A B : J → X → Prop)
    (f : I → J) (x : X)
    (h : ∀ j, ¬ A j x ∧ ¬ B j x) :
    ∀ i, ¬ A (f i) x ∧ ¬ B (f i) x :=
  fun i => h (f i)

theorem noAutomaticClosure :
    ∃ A B : Unit → Prop, ¬ A () ∧ ¬ B () :=
  ⟨fun _ => False, fun _ => False, fun h => h, fun h => h⟩

#print axioms fusion
#print axioms antitone
#print axioms noAutomaticClosure
end Shanti.UniversalResidualIdentity
