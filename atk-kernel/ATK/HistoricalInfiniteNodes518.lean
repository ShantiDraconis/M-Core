import Mathlib.Data.Nat.Basic
/-!
Exact historical constructor and consumer:
mvei-formal-public branch pin 47b641da573dd4efba1288150721eed36498bc66,
branches/Universe-0-0/copilot_formalizar-nodos-infinitos/provers/lean/InfiniteNodes/Core.lean
blob 2b25134ac1a44739d64aa8431116c2d354dbaae2 and Main.lean
blob bf7250b8779585e6a36f1998186c811b7dda7e56.
The historical recursively defined I is not imported; the original recursive
constructor is shown uninhabited using structural elimination. No change of
constructor, no axiom, no coinductive reinterpretation.
-/
universe u
namespace ATK.HistoricalInfiniteNodes518
structure ConstantI : Type u where
  self : ConstantI

theorem no_constantI : ConstantI → False
  | ⟨c⟩ => no_constantI c

theorem no_inhabitant : ¬ Nonempty ConstantI.{u} := by
  rintro ⟨c⟩
  exact no_constantI c

theorem no_empty_input : ¬ Nonempty Empty := by
  rintro ⟨e⟩
  exact Empty.elim e

/-- Original consumer type and body; theorem is repaired to def because the codomain is Type, not Prop. -/
def void_implies_I : Empty → ConstantI := fun e => Empty.elim e

theorem exact_consumer_no_material_witness :
    Nonempty (Empty → ConstantI.{u}) ∧ ¬ Nonempty Empty ∧ ¬ Nonempty ConstantI.{u} :=
  ⟨⟨void_implies_I⟩, no_empty_input, no_inhabitant⟩

#print axioms no_constantI
#print axioms no_inhabitant
#print axioms no_empty_input
#print axioms void_implies_I
#print axioms exact_consumer_no_material_witness
end ATK.HistoricalInfiniteNodes518
