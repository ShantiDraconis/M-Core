import ATK.Integrated.Closure
namespace ATK.Integrated.HypergraphAudit
open ATK.ConsolidatedProof ATK.Integrated
theorem subset_coverage (s : Finset ExtendedNode) (h : s ≠ ∅) :
    s ∈ subsets := by
  simp [subsets, h]
theorem transport_saturation (P : ExtendedNode → Prop)
    (R : Set (Transport P)) (C : Set ExtendedNode)
    (h : ∀ i ∈ C, P i) :
    ∀ i ∈ deductiveClosure P R C, P i :=
  closure_sound P R C h
theorem no_unseeded_false (P : ExtendedNode → Prop)
    (R : Set (Transport P)) (C : Set ExtendedNode)
    (h : ∀ i ∈ C, P i) (i : ExtendedNode) (hn : ¬ P i) :
    i ∉ deductiveClosure P R C :=
  fun hi => hn (transport_saturation P R C h i hi)
end ATK.Integrated.HypergraphAudit
#print axioms ATK.Integrated.HypergraphAudit.subset_coverage
#print axioms ATK.Integrated.HypergraphAudit.transport_saturation
#print axioms ATK.Integrated.HypergraphAudit.no_unseeded_false
