import ATK.SemanticDependencyGraph
namespace ATK.DependencyClosure
/-- A ranking of actual dependency edges suffices for well-foundedness. -/
theorem ranked {α : Type} (edge : α → α → Prop) (rank : α → Nat)
    (h : ∀ a b, edge a b → rank a < rank b) : WellFounded edge :=
  (measure rank).wf.mono h
end ATK.DependencyClosure
