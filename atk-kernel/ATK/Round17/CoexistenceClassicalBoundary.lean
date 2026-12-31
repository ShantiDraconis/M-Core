import ATK.FDEClosure

namespace ATK.Round17
open ATK.FDEClosure

/-- The FDE closure can coexist with either classical truth value. -/
theorem coexistence_every_proposition (P : Prop) :
    Nonempty (CLOSED_FDE (specUm P) 1) :=
  ⟨closedFDE_qualquer P⟩

/-- There is no uniform transport from FDE closure to classical truth. -/
theorem no_fde_transport_positive :
    ¬ ∀ P : Prop, Nonempty (CLOSED_FDE (specUm P) 1) → P := by
  intro h
  exact h False (coexistence_every_proposition False)

/-- There is no uniform transport from FDE closure to classical falsity either. -/
theorem no_fde_transport_negative :
    ¬ ∀ P : Prop, Nonempty (CLOSED_FDE (specUm P) 1) → ¬ P := by
  intro h
  exact h True (coexistence_every_proposition True) trivial

/-- Explicit independent residual branches can be investigated together.
They cannot both be inhabited if the two interpretations are sound
for opposite polarities of one classical proposition. -/
theorem independent_residuals_no_double_discharge (P A B : Prop)
    (f : A → P) (g : B → ¬ P) : ¬ (A ∧ B) :=
  fun ⟨ha, hb⟩ => g hb (f ha)

/-- The exact logical failure of equating open and its defined negation. -/
theorem open_closed_identification_refuted (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := fun hp => h.mp hp hp
  exact hn (h.mpr hn)

end ATK.Round17
#print axioms ATK.Round17.coexistence_every_proposition
#print axioms ATK.Round17.no_fde_transport_positive
#print axioms ATK.Round17.no_fde_transport_negative
#print axioms ATK.Round17.independent_residuals_no_double_discharge
#print axioms ATK.Round17.open_closed_identification_refuted
