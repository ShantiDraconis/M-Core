namespace Rosetta
structure Observation where
  corpus : String
  artifact : String
  position : Nat
  glyph : String
  deriving DecidableEq
inductive Meaning where
  | unestablished
  | candidate (reading : String)
  deriving DecidableEq
def identity (o : Observation) : String × String × Nat × String :=
  (o.corpus, o.artifact, o.position, o.glyph)
theorem identity_injective (a b : Observation) (h : identity a = identity b) : a = b := by
  cases a
  cases b
  simp [identity] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl
theorem numeral_equivalence : (1*2^3+1*2^2 : Nat) = 1*3^2+1*3 := by decide
end Rosetta
