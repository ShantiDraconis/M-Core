import Coexistence
import ExtendedLogic
namespace ShantiCoexistence.InterfaceExtendedLogic
def evidenceState (e : ExtendedLogic.Evidence) : Option State := produce e.positive e.negative
theorem unknown_separate : evidenceState ⟨false,false⟩ = none := rfl
theorem coexistence_exact : evidenceState ⟨true,true⟩ = some .c := rfl
def fromK3 : ExtendedLogic.Truth → Option State
  | .truth => some .t
  | .falsehood => some .f
  | .indeterminate => none
theorem indeterminate_not_c : fromK3 .indeterminate ≠ some .c := by decide
end ShantiCoexistence.InterfaceExtendedLogic
