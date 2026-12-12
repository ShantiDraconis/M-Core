import ATK.FinalRoot

namespace ATK.FinalRootSystem
open ATK.ClosedMath ATK.FinalRoot

/-- Structural scope only: the composer is sound given its explicit inputs.
This does not assert existence of those inputs or fidelity of arbitrary models. -/
def Specification : Prop :=
  ∀ M : Models, PontesRestantes M → Produtores M → Raiz M

theorem composition_sound : Specification :=
  fun _ hP hO => raiz_de_produtores hP hO

/-- Mathematical certification requires actual inputs, not merely a composer. -/
theorem math_from_inputs (M : Models) (p : PontesRestantes M)
    (o : Produtores M) : Raiz M :=
  composition_sound M p o

#print axioms composition_sound
#print axioms math_from_inputs
end ATK.FinalRootSystem
