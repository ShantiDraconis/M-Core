import Mathlib

/-! Research can run without terminal proofs. Certification requires a term of
the exact proposition. The route is data, not an axiom or a decision procedure. -/
namespace ATK.AdaptiveCore

structure Route (C : Prop) where
  name : String
  premise : Prop
  transfer : premise → C

inductive Attempt (C : Prop) where
  | pending (route : Route C)
  | witnessed (route : Route C) (evidence : route.premise)
  | rejected (route : Route C) (refutation : ¬ route.premise)

inductive Endpoint (C : Prop) where
  | openGoal
  | proved (evidence : C)
  | refuted (evidence : ¬ C)

def recover (C : Prop) (a : Attempt C) : Endpoint C :=
  match a with
  | .pending r => .openGoal
  | .witnessed r h => .proved (r.transfer h)
  | .rejected r h => .openGoal

def positive (C : Prop) (s : Endpoint C) : Option (PLift C) :=
  match s with
  | .openGoal => none
  | .proved h => some ⟨h⟩
  | .refuted h => none

def direct (C : Prop) : Route C := ⟨"direct", C, fun h => h⟩

def compose (P C : Prop) (r : Route P) (s : P → C)
    (name : String) : Route C := ⟨name, r.premise, fun h => s (r.transfer h)⟩

def either (C : Prop) (r s : Route C) (name : String) : Route C :=
  ⟨name, r.premise ∨ s.premise, fun h => h.elim r.transfer s.transfer⟩

def both (P Q : Prop) (r : Route P) (s : Route Q)
    (name : String) : Route (P ∧ Q) :=
  ⟨name, r.premise ∧ s.premise, fun h => ⟨r.transfer h.1,s.transfer h.2⟩⟩

theorem pending_no_certificate (C : Prop) (r : Route C) :
    positive C (recover C (.pending r)) = none := rfl

theorem rejected_no_certificate (C : Prop) (r : Route C) (h : ¬ r.premise) :
    positive C (recover C (.rejected r h)) = none := rfl

theorem witnessed_certificate (C : Prop) (r : Route C) (h : r.premise) :
    positive C (recover C (.witnessed r h)) = some ⟨r.transfer h⟩ := rfl

theorem alternative_left (C : Prop) (r s : Route C) (h : r.premise) :
    C := (either C r s "alternative").transfer (Or.inl h)

theorem alternative_right (C : Prop) (r s : Route C) (h : s.premise) :
    C := (either C r s "alternative").transfer (Or.inr h)

theorem rejected_not_endpoint_refutation (P C : Prop) (hC : C) (hP : ¬ P) :
    ¬ P ∧ C := ⟨hP,hC⟩

end ATK.AdaptiveCore

#print axioms ATK.AdaptiveCore.pending_no_certificate
#print axioms ATK.AdaptiveCore.rejected_no_certificate
#print axioms ATK.AdaptiveCore.witnessed_certificate
#print axioms ATK.AdaptiveCore.alternative_left
#print axioms ATK.AdaptiveCore.alternative_right
#print axioms ATK.AdaptiveCore.rejected_not_endpoint_refutation
