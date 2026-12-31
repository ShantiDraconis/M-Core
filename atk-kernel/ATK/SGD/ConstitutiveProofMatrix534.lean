import Lean

namespace ATK.SGD.Constitutive

/-- A route keeps every required proposition in its original position.
No bound is imposed on the length of the list. -/
def AllHolds : List Prop → Prop
  | [] => True
  | p :: ps => p ∧ AllHolds ps

theorem append_iff (xs ys : List Prop) :
    AllHolds (xs ++ ys) ↔ AllHolds xs ∧ AllHolds ys := by
  induction xs with
  | nil => simp [AllHolds]
  | cons p ps ih =>
    simp only [List.cons_append, AllHolds, ih]
    exact ⟨fun ⟨hp, hps, hys⟩ => ⟨⟨hp, hps⟩, hys⟩,
      fun ⟨⟨hp, hps⟩, hys⟩ => ⟨hp, hps, hys⟩⟩

/-- A route is a mathematical implication, not evidence that its premises hold. -/
structure Route (goal : Prop) where
  premises : List Prop
  derive : AllHolds premises → goal

def exactRoute {goal : Prop} (proof : goal) : Route goal :=
  ⟨[], fun _ => proof⟩

/-- Replace a required premise at any position with a complete subroute.
All other premises and their order are retained. -/
def splice {goal p : Prop} (before after : List Prop)
    (outer : AllHolds (before ++ p :: after) → goal)
    (inner : Route p) : Route goal where
  premises := before ++ inner.premises ++ after
  derive := by
    intro h
    have h₁ := (append_iff (before ++ inner.premises) after).mp h
    have h₂ := (append_iff before inner.premises).mp h₁.1
    exact outer ((append_iff before (p :: after)).mpr
      ⟨h₂.1, inner.derive h₂.2, h₁.2⟩)

/-- A route and its actually inhabited premises provide a proof. -/
theorem close {goal : Prop} (route : Route goal)
    (h : AllHolds route.premises) : goal := route.derive h

/-- A matrix is a family of alternatives, not a conjunction of all routes. -/
abbrev Matrix (goal : Prop) := List (Route goal)

def ClosedBy {goal : Prop} (matrix : Matrix goal) : Prop :=
  ∃ r ∈ matrix, AllHolds r.premises

theorem matrix_sound {goal : Prop} (matrix : Matrix goal)
    (h : ClosedBy matrix) : goal := by
  obtain ⟨r, _, hp⟩ := h
  exact close r hp

theorem expand_preserves_coverage {goal : Prop} (old new : Matrix goal)
    (h : ClosedBy old) : ClosedBy (old ++ new) := by
  obtain ⟨r, hm, hp⟩ := h
  exact ⟨r, List.mem_append.mpr (Or.inl hm), hp⟩

/-- An independently proved premise is substituted, not assumed;
the resulting proof obligation loses precisely that premise. -/
theorem splice_known {goal p : Prop} (before after : List Prop)
    (outer : AllHolds (before ++ p :: after) → goal)
    (proof : p) (h : AllHolds (before ++ after)) : goal := by
  apply close (splice before after outer (exactRoute proof))
  simpa [splice, exactRoute] using h

end ATK.SGD.Constitutive

#print axioms ATK.SGD.Constitutive.append_iff
#print axioms ATK.SGD.Constitutive.splice
#print axioms ATK.SGD.Constitutive.close
#print axioms ATK.SGD.Constitutive.matrix_sound
#print axioms ATK.SGD.Constitutive.expand_preserves_coverage
#print axioms ATK.SGD.Constitutive.splice_known
