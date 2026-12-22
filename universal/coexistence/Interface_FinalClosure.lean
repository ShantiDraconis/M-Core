import Coexistence
import FinalClosure
namespace ShantiCoexistence.InterfaceFinalClosure
def internalEvidence (coverage kernel axioms tests : Bool) (internalGaps : Nat) : FinalClosure.Evidence := ⟨coverage,internalGaps,kernel,axioms,tests⟩
theorem no_close_with_gap (c k a t : Bool) (n : Nat) (h : n ≠ 0) : FinalClosure.closedMath (internalEvidence c k a t n) = false := FinalClosure.no_root_with_obligations _ h
theorem close_complete : FinalClosure.closedMath (internalEvidence true true true true 0) = true := rfl
end ShantiCoexistence.InterfaceFinalClosure
