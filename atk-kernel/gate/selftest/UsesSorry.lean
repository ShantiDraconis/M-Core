-- Gate self-test: compiles with a warning, but its axioms include sorryAx, so the check must reject it.
theorem gate_selftest_sorry : (1 : Nat) = 2 := by sorry

#print axioms gate_selftest_sorry
