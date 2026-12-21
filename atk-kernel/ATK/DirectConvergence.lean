import ATK.FinalRootDirectV2

namespace ATK.DirectConvergence

/-- Local producers compose into global proofs along a well-founded relation.
    This is a structural theorem, not a proof of any terminal conjecture. -/
theorem compose {I : Type} {r : I → I → Prop}
    (wf : WellFounded r) (T : I → Prop)
    (step : ∀ i, (∀ j, r j i → T j) → T i) :
    ∀ i, T i := by
  intro i
  exact wf.induction i step

/-- A common independently proved sufficient condition yields every target. -/
theorem common_source {I : Type} {S : Prop} {T : I → Prop}
    (source : S) (transfer : ∀ i, S → T i) : ∀ i, T i :=
  fun i => transfer i source

/-- Mutual implication alone cannot establish either proposition. -/
theorem circularity_counterexample :
    ∃ P Q : Prop, (P → Q) ∧ (Q → P) ∧ ¬ P ∧ ¬ Q :=
  ⟨False, False, fun h => h, fun h => h, fun h => h, fun h => h⟩

/-- A certified local obstruction refutes the conjunction of all targets. -/
theorem obstruction {I : Type} {T : I → Prop}
    (i : I) (h : ¬ T i) : ¬ (∀ j, T j) :=
  fun all => h (all i)

end ATK.DirectConvergence

#print axioms ATK.DirectConvergence.compose
#print axioms ATK.DirectConvergence.common_source
#print axioms ATK.DirectConvergence.circularity_counterexample
#print axioms ATK.DirectConvergence.obstruction
