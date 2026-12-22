import Coexistence
import RootVector
namespace ShantiCoexistence.InterfaceRootVector
def historicalGlobal (c : Carrier RootVector.Closure) : Bool := RootVector.global c.1
theorem global_unchanged (c : RootVector.Closure) (s : State) : historicalGlobal (c,s) = RootVector.global c := rfl
theorem independent_preserved : ∃ c : Carrier RootVector.Closure, c.1.structural = true ∧ c.1.mathematical = false := by
  obtain ⟨c,h,k⟩ := RootVector.structural_independent
  exact ⟨(c,.c),h,k⟩
end ShantiCoexistence.InterfaceRootVector
