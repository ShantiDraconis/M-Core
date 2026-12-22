import Mathlib

/-!
# MCNF — Closure of individual obligations and finite ledgers

A checked proof or refutation resolves one fixed proposition. This is a
logical closure model, not an algorithm deciding arbitrary propositions.
Certificate admissibility (axioms, source provenance, statement fidelity)
must be checked externally. Historical records are retained.
A refuted auxiliary producer does not automatically refute its endpoint.
-/

namespace MCNF.Closure

inductive Evidence (P : Prop) : Type where
  | proved (proof : P)
  | refuted (proof : ¬ P)

inductive LineState (P : Prop) : Type where
  | pending
  | closed (evidence : Evidence P)

def resolve (P : Prop) (state : LineState P)
    (evidence : Evidence P) : LineState P :=
  match state with
  | .pending => .closed evidence
  | .closed previous => .closed previous

def isOpen (P : Prop) (state : LineState P) : Bool :=
  match state with
  | .pending => true
  | .closed evidence => false

theorem resolved_not_open (P : Prop) (state : LineState P)
    (evidence : Evidence P) :
    isOpen P (resolve P state evidence) = false := by
  cases state <;> rfl

theorem resolution_idempotent (P : Prop) (state : LineState P)
    (first : Evidence P) (second : Evidence P) :
    resolve P (resolve P state first) second = resolve P state first := by
  cases state <;> rfl

theorem proof_refutation_exclusive (P : Prop) (hp : P) (hn : ¬ P) :
    False := hn hp

theorem evidence_sound (P : Prop) (evidence : Evidence P) : P ∨ ¬ P := by
  cases evidence with
  | proved hp => exact Or.inl hp
  | refuted hn => exact Or.inr hn

theorem positive_transfer (P C : Prop) (bridge : P → C) (hp : P) :
    C := bridge hp

theorem negative_transfer_equivalence (P C : Prop) (bridge : P ↔ C)
    (hn : ¬ P) : ¬ C := fun hc => hn (bridge.mpr hc)

def eraseCertified (I : Type) [DecidableEq I] (opened : Finset I)
    (i : I) (P : Prop) (evidence : Evidence P) : Finset I :=
  opened.erase i

theorem erased_not_open (I : Type) [DecidableEq I] (opened : Finset I)
    (i : I) (P : Prop) (evidence : Evidence P) :
    i ∉ eraseCertified I opened i P evidence := by
  simp [eraseCertified]

theorem other_obligation_unchanged (I : Type) [DecidableEq I]
    (opened : Finset I) (i j : I) (P : Prop) (evidence : Evidence P)
    (hne : j ≠ i) :
    j ∈ eraseCertified I opened i P evidence ↔ j ∈ opened := by
  simp [eraseCertified, hne]

theorem cardinal_decreases (I : Type) [DecidableEq I] (opened : Finset I)
    (i : I) (P : Prop) (evidence : Evidence P) (hi : i ∈ opened) :
    (eraseCertified I opened i P evidence).card = opened.card - 1 := by
  exact Finset.card_erase_of_mem hi

/-- Ties the certificate to its actual indexed proposition. -/
def closeIndexed (I : Type) [DecidableEq I] (goals : I → Prop)
    (opened : Finset I) (i : I) (evidence : Evidence (goals i)) : Finset I :=
  eraseCertified I opened i (goals i) evidence

theorem indexed_closed_not_open (I : Type) [DecidableEq I]
    (goals : I → Prop) (opened : Finset I) (i : I)
    (evidence : Evidence (goals i)) :
    i ∉ closeIndexed I goals opened i evidence :=
  erased_not_open I opened i (goals i) evidence

theorem seven_positive (P1 P2 P3 P4 P5 P6 P7 : Prop)
    (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4)
    (h5 : P5) (h6 : P6) (h7 : P7) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 :=
  ⟨h1,h2,h3,h4,h5,h6,h7⟩

end MCNF.Closure

#print axioms MCNF.Closure.resolved_not_open
#print axioms MCNF.Closure.resolution_idempotent
#print axioms MCNF.Closure.proof_refutation_exclusive
#print axioms MCNF.Closure.evidence_sound
#print axioms MCNF.Closure.positive_transfer
#print axioms MCNF.Closure.negative_transfer_equivalence
#print axioms MCNF.Closure.erased_not_open
#print axioms MCNF.Closure.other_obligation_unchanged
#print axioms MCNF.Closure.cardinal_decreases
#print axioms MCNF.Closure.indexed_closed_not_open
#print axioms MCNF.Closure.seven_positive
