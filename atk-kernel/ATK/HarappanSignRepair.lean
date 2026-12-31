/-
  Harappan Sign Compositional Structure
  
  This module formalizes the compositional law for Harappan signs,
  particularly the relationship between entity families (373-394) 
  and closure operators (342-348).
  
  Key Theorem: Sign 394 is not independent but a compositional construct:
  394 = Close₃₄₃(373)
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic

namespace ATK.HarappanSignRepair

/-! ## Base Types and Structures -/

/-- Harappan sign identifier -/
def SignID := Fin 417
deriving instance Repr, DecidableEq for SignID

/-- State in the institutional computation system -/
structure State where
  data : ℕ
  certified : Bool
  validated : Bool
  deriving Repr, DecidableEq

/-- Sign families classification -/
inductive Family where
  | Closure    : Family  -- 328-372: closure operators
  | Entity     : Family  -- 373-394: entity/act/carrier
  | Qualified  : Family  -- 342-348: qualified closure operators
  deriving Repr, DecidableEq

/-- Sign type classification -/
structure SignClass where
  id : SignID
  family : Family
  is_operator : Bool
  deriving Repr

/-! ## Core Operators and Functions -/

/-- Base operator type: transforms states -/
def Operator := State → State

/-- Closure operator: seals/validates entities -/
structure ClosureOp where
  base_id : SignID
  apply : Operator
  qualified : Bool

/-- Entity sign: represents objects/acts that can be closed -/
structure EntitySign where
  base_id : SignID
  represents : String
  apply : Operator

/-! ## Sign Instances -/

/-- Sign 373: Entity base -/
def sign373 : EntitySign :=
  { base_id := ⟨373, by decide⟩
  , represents := "vertical_standard"
  , apply := λ s => { s with data := s.data + 373 }
  }

/-- Sign 343: Qualified closure operator (U + I₁) -/
def sign343 : ClosureOp :=
  { base_id := ⟨343, by decide⟩
  , apply := λ s => { s with certified := true, validated := true }
  , qualified := true
  }

/-- Sign 394: Compositional construct -/
def sign394_composed : Operator :=
  λ s => sign343.apply (sign373.apply s)

/-! ## Compositional Law -/

/-- Inter-family composition law:
    Any closure operator c can be applied to any entity e
    to produce a valid institutional record -/
def interfamily_compose (c : ClosureOp) (e : EntitySign) : Operator :=
  λ s => c.apply (e.apply s)

/-- Sign 394 as explicit composition -/
def sign394_explicit : Operator :=
  interfamily_compose sign343 sign373


-- Exact original structures and definitions, without importing unproved claims.
/-- Type for compositional signs -/
structure CompositionalSign where
  base : EntitySign
  closure : ClosureOp
  composed : Operator
  proof : composed = interfamily_compose closure base

/-- Sign 394 is a compositional sign -/
def sign394 : CompositionalSign :=
  { base := sign373
  , closure := sign343
  , composed := sign394_composed
  , proof := rfl
  }


def idleClosure : ClosureOp where
  base_id := ⟨0, by decide⟩
  apply := id
  qualified := false
def idleEntity : EntitySign where
  base_id := ⟨1, by decide⟩
  represents := "identity"
  apply := id
def idleSign : CompositionalSign :=
  ⟨idleEntity, idleClosure, id, rfl⟩
def emptyState : State := ⟨0,false,false⟩

/-- Refutes the literal universal consumer, not the existence of its data type. -/
theorem original_compositional_valid_refuted :
    ¬ (∀ (cs : CompositionalSign) (s : State),
      let result := cs.composed s
      result.certified ∧ result.validated) := by
  intro h
  have h' := h idleSign emptyState
  simp [idleSign, emptyState] at h'

theorem sign394_valid (s : State) :
    let result := sign394.composed s
    result.certified ∧ result.validated := by
  simp [sign394, sign394_composed, sign343]

theorem sign394_data (s : State) : (sign394.composed s).data = s.data + 373 := rfl

/-- Exact repair: the closure's output must certify each state in the entity's image. -/
theorem compositional_valid_iff (cs : CompositionalSign) :
    (∀ s : State, (cs.composed s).certified ∧ (cs.composed s).validated) ↔
    (∀ t : State, (∃ s : State, cs.base.apply s = t) →
      (cs.closure.apply t).certified ∧ (cs.closure.apply t).validated) := by
  rw [cs.proof]
  constructor
  · intro h t ht
    obtain ⟨s, rfl⟩ := ht
    exact h s
  · intro h s
    exact h (cs.base.apply s) ⟨s,rfl⟩

theorem closure_on_entity_repaired (c : ClosureOp) (e : EntitySign)
    (hc : ∀ s, (c.apply s).certified ∧ (c.apply s).validated) (s : State) :
    (interfamily_compose c e s).certified ∧
    (interfamily_compose c e s).validated := hc (e.apply s)

def destructiveClosure : ClosureOp :=
  ⟨⟨2,by decide⟩, fun s => {s with data := s.data + 1}, false⟩

theorem closure_preservation_refuted :
    ¬ ∀ (c : ClosureOp) (s : State), (c.apply s).data = s.data := by
  intro h
  have h' := h destructiveClosure emptyState
  simp [destructiveClosure, emptyState] at h'

theorem entity_modification_refuted :
    ¬ ∀ (e : EntitySign) (s : State), ∃ s', e.apply s = s' ∧ s' ≠ s := by
  intro h
  obtain ⟨s', hs, hn⟩ := h idleEntity emptyState
  exact hn hs.symm

theorem closure_on_entity_certified_refuted :
    ¬ ∀ (c : ClosureOp) (e : EntitySign) (s : State),
      (interfamily_compose c e s).certified = true := by
  intro h
  have h' := h idleClosure idleEntity emptyState
  simp [idleClosure,idleEntity,emptyState,interfamily_compose] at h'

/-- Closure functions as originally defined can always be composed.
    Different identifiers do not imply terminality. -/
theorem closure_terminal_refuted :
    ¬ ∀ c1 c2 : ClosureOp, c1.base_id ≠ c2.base_id →
      ¬∃ c3 : ClosureOp, c3.apply = c2.apply ∘ c1.apply := by
  intro h
  exact h idleClosure destructiveClosure (by decide)
    ⟨⟨⟨3,by decide⟩, destructiveClosure.apply ∘ idleClosure.apply,false⟩, rfl⟩

def addOne : Operator := fun s => {s with data := s.data + 1}
def doubleData : Operator := fun s => {s with data := 2 * s.data}

/-- The historical fold reverses the application order. -/
theorem execution_order_refuted :
    ¬ ∀ (ops : List Operator) (s : State),
      ops.foldl (fun state op => op state) s =
      (ops.foldl (· ∘ ·) id) s := by
  intro h
  have hd := congrArg State.data (h [addOne,doubleData] emptyState)
  change (2 : Nat) = 1 at hd
  contradiction

theorem execution_fold_acc (ops : List Operator) (f : Operator) (s : State) :
    (ops.foldl (fun acc op => op ∘ acc) f) s =
      ops.foldl (fun state op => op state) (f s) := by
  induction ops generalizing f s with
  | nil => rfl
  | cons op ops ih =>
    change (ops.foldl (fun acc op => op ∘ acc) (op ∘ f)) s =
      ops.foldl (fun state op => op state) (op (f s))
    exact ih (op ∘ f) s

theorem execution_is_composition_repaired (ops : List Operator) (s : State) :
    ops.foldl (fun state op => op state) s =
      (ops.foldl (fun acc op => op ∘ acc) id) s :=
  (execution_fold_acc ops id s).symm

end ATK.HarappanSignRepair
#print axioms ATK.HarappanSignRepair.original_compositional_valid_refuted
#print axioms ATK.HarappanSignRepair.sign394_valid
#print axioms ATK.HarappanSignRepair.sign394_data
#print axioms ATK.HarappanSignRepair.compositional_valid_iff
#print axioms ATK.HarappanSignRepair.closure_on_entity_repaired
#print axioms ATK.HarappanSignRepair.closure_preservation_refuted
#print axioms ATK.HarappanSignRepair.entity_modification_refuted
#print axioms ATK.HarappanSignRepair.closure_on_entity_certified_refuted
#print axioms ATK.HarappanSignRepair.closure_terminal_refuted
#print axioms ATK.HarappanSignRepair.execution_order_refuted
#print axioms ATK.HarappanSignRepair.execution_fold_acc
#print axioms ATK.HarappanSignRepair.execution_is_composition_repaired
