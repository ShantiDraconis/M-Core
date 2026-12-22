namespace Shanti.ConstructiveCoverage

-- Only the first residual needs a decision procedure.
-- Stability of the second is an independent obligation.
def cover {A B : Prop} (d : Decidable A)
    (stable : (¬ ¬ B) → B)
    (noGap : ¬ (¬ A ∧ ¬ B)) : PSum A B :=
  match d with
  | .isTrue a => .inl a
  | .isFalse na => .inr (stable (fun nb => noGap ⟨na, nb⟩))

def close {P A B : Prop} (d : Decidable A)
    (stable : (¬ ¬ B) → B)
    (noGap : ¬ (¬ A ∧ ¬ B))
    (pos : A → P) (neg : B → ¬ P) : PSum P (¬ P) :=
  match cover d stable noGap with
  | .inl a => .inl (pos a)
  | .inr b => .inr (neg b)

theorem stableNeg (Q : Prop) : ¬ ¬ (¬ Q) → ¬ Q :=
  fun h q => h (fun nq => nq q)

#print axioms cover
#print axioms close
#print axioms stableNeg
end Shanti.ConstructiveCoverage
