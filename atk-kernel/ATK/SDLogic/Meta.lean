import ATK.SDLogic.Closure
import ATK.SDLogic.Zero
import ATK.SDLogic.Unity
import ATK.SDLogic.Indeterminate
namespace SDLogic
theorem return_to_classical {U V : Universe} (b : Bridge U V)
    (h : Closed U) : Closed V := transfer b h
theorem nonvacuous_model : ∃ U : Universe, ¬ Closed U :=
  ⟨⟨Unit, fun _ => False⟩, fun h => h ()⟩
end SDLogic
#print axioms SDLogic.return_to_classical
#print axioms SDLogic.nonvacuous_model
