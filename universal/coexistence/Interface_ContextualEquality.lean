import Coexistence
import ContextualEquality
namespace ShantiCoexistence.InterfaceContextualEquality
theorem context_preserved {A B : Type} (f : A → B) (a b : A) (s : State) (h : ContextualEquality.EqIn f a b) : transport f (a,s) = transport f (b,s) := Prod.ext h rfl
theorem arithmetic_distinct : ((0 : Nat), State.t) ≠ (1, State.t) := by
  intro h
  exact ContextualEquality.arithmetic_distinct (congrArg Prod.fst h)
end ShantiCoexistence.InterfaceContextualEquality
