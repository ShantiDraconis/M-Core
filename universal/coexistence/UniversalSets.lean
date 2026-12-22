import Coexistence
namespace ShantiCoexistence.UniversalSets

inductive Domain where
  | riemann | yangMills | pnp | beal | bsd | navierStokes | hodge
  deriving DecidableEq, Repr

/-- Each domain has its own carrier and proposition family. -/
structure DomainSpace where
  Object : Type
  Statement : Object → Type
  holds : (x : Object) → Statement x → Prop

structure TaggedObject (D : DomainSpace) where
  object : D.Object
  statement : D.Statement object
  state : State

/-- Tags record evidence, not an assertion of classical truth. -/
def retag {D : DomainSpace} (x : TaggedObject D) (s : State) : TaggedObject D :=
  { x with state := s }

theorem retag_object {D : DomainSpace} (x : TaggedObject D) (s : State) :
    (retag x s).object = x.object := rfl

theorem retag_state {D : DomainSpace} (x : TaggedObject D) (s : State) :
    (retag x s).state = s := rfl

theorem partition (P : α → Prop) (x : α) : P x ∨ ¬ P x := Classical.em _

theorem partition_disjoint (P : α → Prop) (x : α) : ¬ (P x ∧ ¬ P x) :=
  fun h => h.2 h.1

theorem residual_empty_iff {α β : Type} (P : α → Prop)
    (r : α → β) (zero : β) (h : ∀ x, r x = zero ↔ P x) :
    (∀ x, r x = zero) ↔ (∀ x, P x) :=
  ⟨fun a x => (h x).mp (a x), fun a x => (h x).mpr (a x)⟩

theorem transport_membership {α β : Type} (f : α → β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ x, P x → Q (f x))
    (x : α) (hx : P x) : Q (f x) := h x hx

theorem transport_composition {α β γ : Type} (f : α → β) (g : β → γ)
    (P : α → Prop) (Q : β → Prop) (R : γ → Prop)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → R (g y)) :
    ∀ x, P x → R (g (f x)) := fun x hx => hg (f x) (hf x hx)

theorem equivalence_membership {α β : Type} (f : α → β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ x, P x ↔ Q (f x))
    (x : α) : P x ↔ Q (f x) := h x

theorem difference_empty_iff {α : Type} (P Q : α → Prop) :
    (¬ ∃ x, Q x ∧ ¬ P x) ↔ (∀ x, Q x → P x) := by
  classical
  constructor
  · intro h x hx
    exact Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)
  · intro h ⟨x, hq, hp⟩
    exact hp (h x hq)

structure BealTuple where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat

def BealSolution (t : BealTuple) : Prop :=
  0 < t.a ∧ 0 < t.b ∧ 0 < t.c ∧
  2 < t.x ∧ 2 < t.y ∧ 2 < t.z ∧
  t.a ^ t.x + t.b ^ t.y = t.c ^ t.z

def CommonPrime (t : BealTuple) : Prop :=
  ∃ p : Nat, 1 < p ∧
    (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧
    p ∣ t.a ∧ p ∣ t.b ∧ p ∣ t.c

def PrimitiveBeal (t : BealTuple) : Prop :=
  BealSolution t ∧ ¬ CommonPrime t

theorem beal_empty_iff :
    (¬ ∃ t, PrimitiveBeal t) ↔
      (∀ t, BealSolution t → CommonPrime t) :=
  difference_empty_iff CommonPrime BealSolution

end ShantiCoexistence.UniversalSets
