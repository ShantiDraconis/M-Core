-- Gate self-test: must fail to compile (type error). Core Lean only, no Mathlib.
theorem gate_selftest_false : (1 : Nat) = 2 := rfl

#print axioms gate_selftest_false
