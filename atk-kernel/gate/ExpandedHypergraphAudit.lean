import ATK.Integrated.Closure

open ATK.ConsolidatedProof
theorem audit_node_count : Fintype.card ExtendedNode = 14 := by decide
theorem audit_directed_pairs : extendedPairs.card = 196 := by
  rw [extendedPairs, Finset.card_product, Finset.card_univ, audit_node_count]
theorem audit_subsets : ATK.Integrated.subsets.card = 16383 := by
  rw [ATK.Integrated.subsets,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_univ, audit_node_count]
  decide
#print axioms audit_node_count
#print axioms audit_directed_pairs
#print axioms audit_subsets
