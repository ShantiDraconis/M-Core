namespace RootVector
structure Closure where
  structural : Bool
  logical : Bool
  numeric : Bool
  semantic : Bool
  index : Bool
  kernel : Bool
  mathematical : Bool
def global (c : Closure) : Bool :=
  c.structural && c.logical && c.numeric && c.semantic && c.index && c.kernel && c.mathematical
theorem structural_independent : ∃ c : Closure, c.structural = true ∧ c.mathematical = false := by
  exact ⟨⟨true, false, false, false, false, false, false⟩, rfl, rfl⟩
theorem global_requires_math (c : Closure) (h : global c = true) : c.mathematical = true := by
  cases c with
  | mk s l n m i k p => cases p <;> simp [global] at h ⊢
end RootVector
