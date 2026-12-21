import Mathlib
namespace ATK.AxiomaticRoot
variable (Index : Type) (Verified : Index → Prop)
axiom rootExistence : ∃ i : Index, Verified i
noncomputable def witness : { i : Index // Verified i } :=
  ⟨Classical.choose (rootExistence Index Verified),
   Classical.choose_spec (rootExistence Index Verified)⟩
#print axioms witness
end ATK.AxiomaticRoot
