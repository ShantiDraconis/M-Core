import Mathlib
namespace MCore.SemanticPilot
inductive NullKind where
  | nullValue | noneValue | undefinedValue | nanValue
  deriving DecidableEq
inductive Measurement (α : Type) where
  | measured (value : α)
  | unavailable (kind : NullKind)
def value? {α : Type} : Measurement α → Option α
  | .measured x => some x
  | .unavailable _ => none
theorem measured_value (x : ℝ) : value? (.measured x) = some x := rfl
theorem unavailable_value (k : NullKind) :
    value? (α := ℝ) (.unavailable k) = none := rfl
theorem zero_not_unavailable (k : NullKind) :
    Measurement.measured (0 : ℝ) ≠ Measurement.unavailable k := by
  intro h
  cases h
#check NullKind.nullValue
#check NullKind.noneValue
#check NullKind.undefinedValue
#check NullKind.nanValue
#check Measurement.measured
#check Measurement.unavailable
#check @value?
#check measured_value
#check unavailable_value
#check zero_not_unavailable
#check (none : Option ℝ)
#check (some (0 : ℝ))
#check (0 : ℝ)
#check @Option.map
#check @Option.bind
#check @Option.getD
#check @PLift
#check @False.elim
#check @sub_eq_zero
#check @dist
#print axioms measured_value
#print axioms unavailable_value
#print axioms zero_not_unavailable
end MCore.SemanticPilot
