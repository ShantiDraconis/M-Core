import ATK.SDLogic.Logic
namespace SDLogic
inductive Endpoint where
  | zero | unit | infinity | interior (x : ℝ)
def identify : Endpoint → Option ℝ
  | .interior x => some x
  | _ => none
theorem endpoint_equivalence :
    identify .zero = identify .unit ∧ identify .unit = identify .infinity :=
  ⟨rfl,rfl⟩
theorem nontrivial : identify (.interior 2) ≠ identify .zero := by
  simp [identify]
end SDLogic
#print axioms SDLogic.endpoint_equivalence
#print axioms SDLogic.nontrivial
