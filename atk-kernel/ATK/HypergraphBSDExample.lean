import ATK.ConsolidatedProof
import ATK.HypergraphTermination

/-! A concrete typed connection in the existing hypergraph, not a terminal proof. -/

namespace ATK.HypergraphBSDExample

open ATK.ConsolidatedProof

inductive Node
  | refined
  | modularity
  deriving DecidableEq

def obligation : Node → Prop
  | .refined => ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto
  | .modularity => ATK.LigacaoBSD.Modularidade

/-- The edge carries the actual proof O7 → modularity, not just a label. -/
def refinedRule : Transport obligation where
  premises := {.refined}
  target := .modularity
  sound h := ATK.BSDContinuationBound.modularidade_of_refined
    (h .refined (Finset.mem_singleton_self Node.refined))

/-- An available rule by itself does not produce a new theorem without its premise. -/
theorem no_seed_no_closure :
    deductiveClosure obligation ({refinedRule} : Set (Transport obligation)) (∅ : Set Node) = ∅ := by
  ext i
  constructor
  · intro h
    apply h (∅ : Set Node) (by simp)
    intro rule hr hpre
    have eq : rule = refinedRule := Set.mem_singleton_iff.mp hr
    subst rule
    exact False.elim (hpre .refined (Finset.mem_singleton_self Node.refined))
  · intro h
    exact h.elim

theorem covers_two_nodes :
    rigidCore (Set.univ : Set Node)
      (deductiveClosure obligation ({refinedRule} : Set (Transport obligation))
        ({.refined} : Set Node)) = ∅ := by
  apply (rigidCore_empty_iff _ _).2
  intro i _
  change ∀ D : Set Node, ({.refined} : Set Node) ⊆ D →
    (∀ r ∈ ({refinedRule} : Set (Transport obligation)),
      (∀ j ∈ r.premises, j ∈ D) → r.target ∈ D) → i ∈ D
  intro D hD hR
  have h0 : Node.refined ∈ D := hD (Set.mem_singleton _)
  cases i with
  | refined => exact h0
  | modularity =>
    exact hR refinedRule (Set.mem_singleton _) (fun j hj => by
      have hj' : j = Node.refined := by simpa [refinedRule] using hj
      simpa [hj'] using h0)

theorem both_of_refined (h : obligation .refined) : ∀ i : Node, obligation i := by
  intro i
  refine global_from_empty_core obligation {refinedRule} Set.univ ({.refined} : Set Node) ?_
    covers_two_nodes i (Set.mem_univ i)
  intro j hj
  have eq : j = Node.refined := Set.mem_singleton_iff.mp hj
  simpa [eq] using h

end ATK.HypergraphBSDExample

#print axioms ATK.HypergraphBSDExample.no_seed_no_closure
#print axioms ATK.HypergraphBSDExample.covers_two_nodes
#print axioms ATK.HypergraphBSDExample.both_of_refined
