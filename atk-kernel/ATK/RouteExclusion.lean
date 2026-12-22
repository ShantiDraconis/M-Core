namespace Shanti.RouteExclusion

-- A counterexample rejects only the stated implication.
theorem rejectSufficiency {A P : Prop} (a : A) (np : ¬ P) :
    ¬ (A → P) := fun f => np (f a)

-- Strengthening is not automatically rejected by a counterexample to A.
theorem rejectIfCounterexampleSurvives {A B P : Prop}
    (a : A) (b : B) (np : ¬ P) : ¬ (A ∧ B → P) :=
  fun f => np (f ⟨a, b⟩)

-- Independent sufficient evidence can still close the target.
theorem independentRoute {B P : Prop} (b : B) (f : B → P) : P := f b

#print axioms rejectSufficiency
#print axioms rejectIfCounterexampleSurvives
#print axioms independentRoute
end Shanti.RouteExclusion
