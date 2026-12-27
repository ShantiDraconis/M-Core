import Mathlib.Data.List.Basic

/-! A typed transition model for the PUCA coordinator. The evidence fields
are propositions in the kernel, not external status strings. It is an
operational soundness lemma, not a proof of any millennium conjecture. -/
namespace ATK.PUCAStateSoundness

inductive Stage
  | pending | ready | running | candidate | review | certified | integrated | closed
  deriving DecidableEq, Repr

def Ready {ι : Type*} (deps : List ι) (certified : ι → Prop) : Prop :=
  ∀ j ∈ deps, certified j

/-- A certificate must inhabit the actual proposition, and integration
must prove the original consumer conclusion. Faithfulness is a separate
explicit proposition, not a status or Boolean. -/
inductive State (P Consumer Faithful Prereqs : Prop) : Stage → Type
  | pending : State P Consumer Faithful Prereqs .pending
  | ready (h : Prereqs) : State P Consumer Faithful Prereqs .ready
  | running (h : Prereqs) : State P Consumer Faithful Prereqs .running
  | candidate (h : Prereqs) (term : String) : State P Consumer Faithful Prereqs .candidate
  | review (h : Prereqs) (term : String) : State P Consumer Faithful Prereqs .review
  | certified (h : Prereqs) (p : P) : State P Consumer Faithful Prereqs .certified
  | integrated (h : Prereqs) (p : P) (c : Consumer) : State P Consumer Faithful Prereqs .integrated
  | closed (h : Prereqs) (p : P) (c : Consumer) (f : Faithful) : State P Consumer Faithful Prereqs .closed

inductive Step {P Consumer Faithful Prereqs : Prop} :
    {a b : Stage} → State P Consumer Faithful Prereqs a →
    State P Consumer Faithful Prereqs b → Prop
  | prepare (h : Prereqs) : Step .pending (.ready h)
  | start (h : Prereqs) : Step (.ready h) (.running h)
  | propose (h : Prereqs) (t : String) : Step (.running h) (.candidate h t)
  | submit (h : Prereqs) (t : String) : Step (.candidate h t) (.review h t)
  | certify (h : Prereqs) (t : String) (p : P) : Step (.review h t) (.certified h p)
  | integrate (h : Prereqs) (p : P) (c : Consumer) : Step (.certified h p) (.integrated h p c)
  | finish (h : Prereqs) (p : P) (c : Consumer) (f : Faithful) :
      Step (.integrated h p c) (.closed h p c f)

theorem closed_sound {P C F D : Prop} (s : State P C F D .closed) : P ∧ C ∧ F ∧ D := by
  cases s with | closed d p c f => exact ⟨p,c,f,d⟩

theorem ready_sound {P C F : Prop} {ι : Type*} {deps : List ι} {cert : ι → Prop}
    (s : State P C F (Ready deps cert) .ready) :
    ∀ j ∈ deps, cert j := by
  cases s with | ready h => exact h

theorem closed_requires_producer {P C F D : Prop} (h : ¬P) :
    IsEmpty (State P C F D .closed) :=
  ⟨fun s => h (closed_sound s).1⟩

theorem candidate_is_not_proof : Nonempty (State False False False True .candidate) :=
  ⟨.candidate trivial "candidate only"⟩

theorem no_terminal_from_candidate :
    Nonempty (State False False False True .candidate) ∧
    IsEmpty (State False False False True .closed) :=
  ⟨candidate_is_not_proof,closed_requires_producer id⟩

/-- Seven target statements must actually be inhabited. This theorem
does not provide the seven proofs; it only checks composition. -/
theorem all_terminal_sound (P C F D : Fin 7 → Prop)
    (s : ∀ i, State (P i) (C i) (F i) (D i) .closed) :
    ∀ i, P i ∧ C i ∧ F i ∧ D i :=
  fun i => closed_sound (s i)

end ATK.PUCAStateSoundness
#print axioms ATK.PUCAStateSoundness.closed_sound
#print axioms ATK.PUCAStateSoundness.ready_sound
#print axioms ATK.PUCAStateSoundness.closed_requires_producer
#print axioms ATK.PUCAStateSoundness.no_terminal_from_candidate
#print axioms ATK.PUCAStateSoundness.all_terminal_sound
