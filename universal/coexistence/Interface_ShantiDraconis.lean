import Coexistence
import FinalClosure
namespace ShantiCoexistence.InterfaceShantiDraconis
-- Independent scoped policy; not an import or certification of the historical MCore dependency.
def eligible (coverage : Bool) (internalGaps : Nat) (kernel : Bool) : Bool :=
  coverage && (internalGaps == 0) && kernel
theorem no_internal_gap (c k : Bool) (n : Nat) (h : n ≠ 0) : eligible c n k = false := by
  simp [eligible,h]
theorem eligible_complete : eligible true 0 true = true := rfl
end ShantiCoexistence.InterfaceShantiDraconis
