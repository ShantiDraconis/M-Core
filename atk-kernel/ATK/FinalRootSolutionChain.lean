import ATK.FinalRootUnifiedEvidence
import ATK.ConstructiveCoverage

namespace Shanti.SolutionChain

structure Specification (I : Type) where
  P : I → Prop
  A : I → Prop
  B : I → Prop

structure Evidence {I : Type} (S : Specification I) where
  positive : ∀ i, S.A i → S.P i
  negative : ∀ i, S.B i → ¬ S.P i
  decideA : ∀ i, Decidable (S.A i)
  stableB : ∀ i, ¬ ¬ S.B i → S.B i
  noGap : ∀ i, ¬ (¬ S.A i ∧ ¬ S.B i)

def coverage {I : Type} {S : Specification I} (e : Evidence S) (i : I) :
    PSum (S.A i) (S.B i) :=
  Shanti.ConstructiveCoverage.cover (e.decideA i) (e.stableB i) (e.noGap i)

theorem exclusive {I : Type} {S : Specification I} (e : Evidence S) (i : I) :
    ¬ (S.A i ∧ S.B i) :=
  fun h => e.negative i h.2 (e.positive i h.1)

def terminal {I : Type} {S : Specification I} (e : Evidence S) :
    ∀ i, PSum (S.P i) (¬ S.P i) :=
  fun i => match coverage e i with
    | .inl a => .inl (e.positive i a)
    | .inr b => .inr (e.negative i b)

-- No concrete Evidence for the seven problems is asserted here.
#print axioms coverage
#print axioms exclusive
#print axioms terminal
end Shanti.SolutionChain
