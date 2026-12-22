import Mathlib
namespace MCore.SemanticPilot
inductive MissingKind where
  | nullValue | noneValue | undefinedValue | nanValue
  deriving DecidableEq
inductive Observation (α : Type) where
  | measured (value : α)
  | missing (kind : MissingKind)
def measuredValue : Observation α → Option α
  | .measured x => some x
  | .missing _ => none
theorem missing_not_measured (k : MissingKind) (x : α) :
    measuredValue (Observation.missing k : Observation α) ≠ some x := by
  simp [measuredValue]
theorem measured_zero : measuredValue (Observation.measured (0 : ℝ)) = some 0 := rfl
#check MissingKind
#check MissingKind.nullValue
#check MissingKind.noneValue
#check MissingKind.undefinedValue
#check MissingKind.nanValue
#check Observation
#check Observation.measured
#check Observation.missing
#check measuredValue
#check missing_not_measured
#check measured_zero
#check (Observation.measured (0 : ℝ))
#check (Observation.missing MissingKind.nullValue : Observation ℝ)
#check (Observation.missing MissingKind.noneValue : Observation ℝ)
#check (Observation.missing MissingKind.undefinedValue : Observation ℝ)
#check (Observation.missing MissingKind.nanValue : Observation ℝ)
#check (measuredValue (Observation.measured (0 : ℝ)))
#check (measuredValue (Observation.missing MissingKind.nullValue : Observation ℝ))
#check (measuredValue (Observation.missing MissingKind.noneValue : Observation ℝ))
#check (measuredValue (Observation.missing MissingKind.nanValue : Observation ℝ))
#print axioms missing_not_measured
#print axioms measured_zero
end MCore.SemanticPilot
