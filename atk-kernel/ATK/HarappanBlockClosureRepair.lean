/-
Block 328-372 Operator Algebra - Lean 4 Formal Verification

This file provides a formal verification of the operator algebra for Indus script
symbols 328-372. These symbols form a continuous parametric space based on a single
base body (cup/receptacle) modulated by discrete graphic operators.

Mathematical Foundation:
    s_i = O_i(U₀), i ∈ [328, 372]

Where:
    U₀ = base body (receptacle/closure)
    O_i = combination of minimal graphic operators
-/

namespace ATK.HarappanBlockClosureRepair

-- ============================================================================
-- Basic Definitions
-- ============================================================================

/-- Types of graphic operators that can modify the base cup -/
inductive OperatorType : Type where
  | prongs : OperatorType    -- P_k: Multiple channels/entities
  | internal : OperatorType  -- I_k: Internal qualification
  | hatching : OperatorType  -- H: Consummated closure
  | lateral : OperatorType   -- L_α: Jurisdictional context
  | base : OperatorType      -- B_k: Anchored support
  | emphasis : OperatorType  -- E: Exception/priority
  deriving Repr, BEq, DecidableEq

/-- States of closure for cup symbols -/
inductive ClosureState : Type where
  | potential : ClosureState      -- Base state, unmodified
  | multiplexed : ClosureState    -- Multiple channels (P_k applied)
  | qualified : ClosureState      -- Regime applied (I_k applied)
  | confirmed : ClosureState      -- Reinforced closure (I_1)
  | reinforced : ClosureState     -- Stronger closure (I_2)
  | consummated : ClosureState    -- Final, irreversible (H applied)
  | contextual : ClosureState     -- Under jurisdiction (L_α applied)
  | anchored : ClosureState       -- Material support (B_k applied)
  | exceptional : ClosureState    -- Priority/exception (E applied)
  | complex : ClosureState        -- Multiple operators combined
  deriving Repr, BEq, DecidableEq

/-- A graphic operator with optional parameter -/
structure Operator where
  opType : OperatorType
  parameter : Nat
  deriving Repr, BEq

/-- The invariant base cup U₀ -/
structure BaseCup where
  structuralClass : String
  openTop : Bool
  stableBase : Bool
  bilateralSymmetry : Bool
  deriving Repr

/-- Default base cup with closure properties -/
def defaultBaseCup : BaseCup := {
  structuralClass := "closure"
  openTop := true
  stableBase := true
  bilateralSymmetry := true
}

/-- Symbol ID type restricted to range [328, 372] -/
structure SymbolId where
  value : Nat
  h : 328 ≤ value ∧ value ≤ 372
  deriving Repr

namespace SymbolId

-- Constructor already supplied by structure declaration.

instance : OfNat SymbolId n where
  ofNat := 
    if h : 328 ≤ n ∧ n ≤ 372 then
      ⟨n, h⟩
    else
      ⟨328, by decide⟩

end SymbolId

/-- A symbol in block 328-372 as U₀ + operators -/
structure Symbol328_372 where
  symbolId : SymbolId
  base : BaseCup
  operators : List Operator
  deriving Repr

-- ============================================================================
-- State Computation
-- ============================================================================

/-- Compute the closure state based on applied operators -/
def computeState (operators : List Operator) : ClosureState :=
  match operators with
  | [] => ClosureState.potential
  | ops =>
    -- Check for hatching (consummated state)
    if ops.any (fun op => op.opType == OperatorType.hatching) then
      ClosureState.consummated
    -- Check for multiple operators (complex)
    else if ops.length > 1 then
      ClosureState.complex
    -- Single operator cases
    else
      match ops.head? with
      | some op =>
        match op.opType with
        | OperatorType.prongs => ClosureState.multiplexed
        | OperatorType.internal =>
          if op.parameter == 1 then ClosureState.confirmed
          else if op.parameter == 2 then ClosureState.reinforced
          else ClosureState.qualified
        | OperatorType.lateral => ClosureState.contextual
        | OperatorType.base => ClosureState.anchored
        | OperatorType.emphasis => ClosureState.exceptional
        | OperatorType.hatching => ClosureState.consummated
      | none => ClosureState.potential


/-- Valid state transitions for the DFA -/
def validTransition (src : ClosureState) (op : OperatorType) (to : ClosureState) : Prop :=
  match src, op, to with
  | ClosureState.potential, OperatorType.prongs, ClosureState.multiplexed => True
  | ClosureState.potential, OperatorType.internal, ClosureState.qualified => True
  | ClosureState.potential, OperatorType.hatching, ClosureState.consummated => True
  | ClosureState.potential, OperatorType.lateral, ClosureState.contextual => True
  | ClosureState.potential, OperatorType.base, ClosureState.anchored => True
  | ClosureState.potential, OperatorType.emphasis, ClosureState.exceptional => True
  | ClosureState.multiplexed, OperatorType.internal, ClosureState.complex => True
  | ClosureState.multiplexed, OperatorType.hatching, ClosureState.consummated => True
  | ClosureState.qualified, OperatorType.prongs, ClosureState.complex => True
  | ClosureState.qualified, OperatorType.hatching, ClosureState.consummated => True
  | ClosureState.contextual, OperatorType.emphasis, ClosureState.exceptional => True
  | ClosureState.contextual, OperatorType.hatching, ClosureState.consummated => True
  | ClosureState.anchored, OperatorType.prongs, ClosureState.complex => True
  | ClosureState.anchored, OperatorType.hatching, ClosureState.consummated => True
  | ClosureState.complex, OperatorType.hatching, ClosureState.consummated => True
  | _, _, _ => False


def closureClassInvariant (s : Symbol328_372) : Prop :=
  s.base.structuralClass = "closure"

def validOperatorComposition (ops : List Operator) : Prop :=
  (ops.filter (fun op => op.opType == OperatorType.hatching)).length ≤ 1

theorem hatching_is_final (ops : List Operator) :
    ops.any (fun op => op.opType == OperatorType.hatching) →
    computeState ops = ClosureState.consummated := by
  cases ops with
  | nil => simp
  | cons op ops =>
    intro h
    simp only [computeState]
    rw [if_pos h]

/-- Actual original state-computation law; prior proof contained sorry. -/
theorem prongs_indicates_multiplexation (ops : List Operator) :
    ops.any (fun op => op.opType == OperatorType.prongs) →
    (computeState ops == ClosureState.multiplexed ∨
     computeState ops == ClosureState.complex ∨
     computeState ops == ClosureState.consummated) := by
  intro h
  cases ops with
  | nil => simp at h
  | cons op rest =>
    cases rest with
    | nil =>
      cases op with
      | mk typ prm =>
        cases typ
        · left; rfl
        all_goals contradiction
    | cons op' rest =>
      by_cases hh : (op :: op' :: rest).any (fun op => op.opType == OperatorType.hatching) = true
      · right; right
        rw [hatching_is_final _ hh]
        rfl
      · right; left
        simp only [computeState]
        rw [if_neg hh]
        rfl

def CanReachByOriginalTwoSteps (src : ClosureState) : Prop :=
    validTransition src OperatorType.hatching ClosureState.consummated ∨
    ∃ mid : ClosureState, validTransition src OperatorType.prongs mid ∧
                          validTransition mid OperatorType.hatching ClosureState.consummated

/-- The exact six states that the original transition relation can close. -/
theorem original_reachability_iff (src : ClosureState) :
    CanReachByOriginalTwoSteps src ↔
      src = ClosureState.potential ∨ src = ClosureState.multiplexed ∨
      src = ClosureState.qualified ∨ src = ClosureState.contextual ∨
      src = ClosureState.anchored ∨ src = ClosureState.complex := by
  cases src <;> constructor <;> intro h
  all_goals
    first
    | (solve | simp)
    | (exact Or.inl (by trivial))
    | (exfalso; rcases h with hh | ⟨mid,hm,_⟩
       · contradiction
       · cases mid <;> contradiction)
    | (simp at h)

theorem original_reachability_refuted :
    ¬ ∀ src : ClosureState, src ≠ ClosureState.consummated →
      CanReachByOriginalTwoSteps src := by
  intro h
  have h' := (original_reachability_iff .confirmed).mp (h .confirmed (by decide))
  simp at h'

/-- Corrected transition extension makes hatching final src every non-final
    state while leaving all old transitions available. -/
def repairedTransition (src : ClosureState) (op : OperatorType) (to : ClosureState) : Prop :=
  validTransition src op to ∨
    (src ≠ ClosureState.consummated ∧ op = OperatorType.hatching ∧ to = ClosureState.consummated)

theorem repaired_hatching_reaches (src : ClosureState)
    (h : src ≠ ClosureState.consummated) :
    repairedTransition src .hatching .consummated :=
  Or.inr ⟨h,rfl,rfl⟩

theorem repaired_final_terminal (op : OperatorType) (to : ClosureState) :
    ¬ repairedTransition .consummated op to := by
  intro h
  rcases h with h | h
  · cases op <;> cases to <;> contradiction
  · exact h.1 rfl

def outsideClosure : Symbol328_372 :=
  ⟨⟨328, by decide⟩, {defaultBaseCup with structuralClass := "other"}, []⟩

theorem unrestricted_global_law_refuted :
    ¬ ∀ s : Symbol328_372, closureClassInvariant s := by
  intro h
  have h' := h outsideClosure
  simp [closureClassInvariant,outsideClosure] at h'

/-- The original row's antecedent never enters the trivial conclusion. -/
theorem original_consumer_replayed (s : Symbol328_372) :
    s.base.structuralClass = "closure" → True :=
  fun _ => True.intro

/-- Real invariant: change operators while keeping a certified base class. -/
theorem operators_preserve_class (s : Symbol328_372) (ops : List Operator) :
    closureClassInvariant { s with operators := s.operators ++ ops } ↔ closureClassInvariant s :=
  Iff.rfl

def validSymbol (id : SymbolId) (ops : List Operator) :
    {s : Symbol328_372 // closureClassInvariant s} :=
  ⟨⟨id,defaultBaseCup,ops⟩, rfl⟩

def appendCertified (s : {s : Symbol328_372 // closureClassInvariant s}) (ops : List Operator) :
    {s : Symbol328_372 // closureClassInvariant s} :=
  ⟨{s.1 with operators := s.1.operators ++ ops}, s.2⟩

end ATK.HarappanBlockClosureRepair
#print axioms ATK.HarappanBlockClosureRepair.hatching_is_final
#print axioms ATK.HarappanBlockClosureRepair.prongs_indicates_multiplexation
#print axioms ATK.HarappanBlockClosureRepair.original_reachability_iff
#print axioms ATK.HarappanBlockClosureRepair.original_reachability_refuted
#print axioms ATK.HarappanBlockClosureRepair.repaired_hatching_reaches
#print axioms ATK.HarappanBlockClosureRepair.repaired_final_terminal
#print axioms ATK.HarappanBlockClosureRepair.unrestricted_global_law_refuted
#print axioms ATK.HarappanBlockClosureRepair.original_consumer_replayed
#print axioms ATK.HarappanBlockClosureRepair.operators_preserve_class
#print axioms ATK.HarappanBlockClosureRepair.validSymbol
#print axioms ATK.HarappanBlockClosureRepair.appendCertified
