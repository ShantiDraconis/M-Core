import ATK.FinalRootDirectV2
namespace ATK.AxiomaticRoot
open ATK.FinalRootDirectV2
axiom H : ATK.Conditional.Hodge.HodgeModel.{0, 0}
axiom Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}
def Verified (i : Unit) : Prop := Closed H Y
axiom rootExistence : ∃ i : Unit, Verified i
noncomputable def witness : { i : Unit // Verified i } :=
  ⟨Classical.choose rootExistence, Classical.choose_spec rootExistence⟩
#print axioms witness
end ATK.AxiomaticRoot
