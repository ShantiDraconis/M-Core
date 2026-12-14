import ATK.SDLogic.Logic
namespace SDLogic
inductive ValueState where
  | exact (x : ℝ) | unknown | undefined | divergent | indeterminate
theorem unknown_not_zero : ValueState.unknown ≠ ValueState.exact 0 := by
  intro h
  cases h
end SDLogic
#print axioms SDLogic.unknown_not_zero
