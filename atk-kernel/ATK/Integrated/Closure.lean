import ATK.Integrated.MaterialProofs
namespace ATK.Integrated
open ATK.ConsolidatedProof
theorem integrated_closure {I : Type*} (P : I → Prop) (R : Set (Transport P))
    (U C : Set I) (h : ∀ i ∈ C, P i)
    (empty : rigidCore U (deductiveClosure P R C) = ∅) : ∀ i ∈ U, P i :=
  global_from_empty_core P R U C h empty
end ATK.Integrated
#print axioms ATK.Integrated.integrated_closure
