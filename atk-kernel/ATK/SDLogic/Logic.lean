import Mathlib
namespace SDLogic
structure Universe where
  Carrier : Type
  Holds : Carrier → Prop
def Closed (U : Universe) : Prop := ∀ x, U.Holds x
end SDLogic
