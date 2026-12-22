import Rosetta
namespace Rosetta
inductive Point where
  | fundamental
  | observed (o : Observation)
  deriving DecidableEq
def transport {A B : Type} (decodeA : A → Nat) (decodeB : B → Nat) (f : A → B) : Prop :=
  ∀ a, decodeB (f a) = decodeA a
theorem transport_comp {A B C : Type} (da : A → Nat) (db : B → Nat) (dc : C → Nat)
    (f : A → B) (g : B → C) (hf : transport da db f) (hg : transport db dc g) :
    transport da dc (g ∘ f) := by
  intro a
  exact (hg (f a)).trans (hf a)
theorem fundamental_distinct (o : Observation) : Point.fundamental ≠ Point.observed o := by
  intro h
  cases h
end Rosetta
