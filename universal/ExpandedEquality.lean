import ContextualEquality
namespace ExpandedEquality
inductive Closure {A : Type} (R : A → A → Prop) : A → A → Prop where
  | edge {a b} : R a b → Closure R a b
  | refl (a) : Closure R a a
  | symm {a b} : Closure R a b → Closure R b a
  | trans {a b c} : Closure R a b → Closure R b c → Closure R a c
theorem minimal {A : Type} {R S : A → A → Prop}
    (inc : ∀ a b, R a b → S a b)
    (hr : ∀ a, S a a)
    (hs : ∀ a b, S a b → S b a)
    (ht : ∀ a b c, S a b → S b c → S a c)
    {a b : A} (h : Closure R a b) : S a b := by
  induction h with
  | edge h => exact inc _ _ h
  | refl a => exact hr a
  | symm _ ih => exact hs _ _ ih
  | trans _ _ ih1 ih2 => exact ht _ _ _ ih1 ih2
inductive Endpoint where
  | zero
  | infinity
  deriving DecidableEq
def invert : Endpoint → Endpoint
  | .zero => .infinity
  | .infinity => .zero
def orbitEdge (a b : Endpoint) : Prop := invert a = b
theorem inversion_involutive (a : Endpoint) : invert (invert a) = a := by
  cases a <;> rfl
theorem zero_infinity_orbit : Closure orbitEdge .zero .infinity :=
  Closure.edge rfl
theorem endpoints_distinct : Endpoint.zero ≠ Endpoint.infinity := by decide
end ExpandedEquality
