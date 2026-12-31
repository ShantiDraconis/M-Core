import Mathlib.Tactic.Basic

namespace ATK.HarappanStateRepair

-- Core types for state logic

-- State components
inductive StateComponent where
  | authority : StateComponent
  | agent : StateComponent
  | object : StateComponent
  | quantity : StateComponent
  | closure : StateComponent
  deriving Repr, DecidableEq

-- Modal operators
inductive ModalOp where
  | valid : ModalOp        -- State is validated
  | necessary : ModalOp    -- Must hold
  | possible : ModalOp     -- May hold
  deriving Repr, DecidableEq

-- Position in inscription (explicit structural position)
inductive InscriptionPosition where
  | initial : InscriptionPosition
  | medial : InscriptionPosition
  | final : InscriptionPosition
  deriving Repr, DecidableEq

-- Sign with positional and logical properties
structure StateSign where
  id : String
  component : StateComponent
  position : InscriptionPosition
  deriving Repr

-- State declaration structure
structure StateDeclaration where
  authority : Option StateSign
  agent : Option StateSign
  object : StateSign
  quantity : Option Nat
  closure : StateSign
  deriving Repr

-- Inscription as sequence of signs
def Inscription := List StateSign

-- Properties of state declarations

-- Property 1: Closure is obligatory and final
def has_valid_closure (decl : StateDeclaration) : Prop :=
  decl.closure.component = StateComponent.closure ∧
  decl.closure.position = InscriptionPosition.final

-- Property 2: Object is required
def has_object (decl : StateDeclaration) : Prop :=
  decl.object.component = StateComponent.object

-- Property 3: At least one of authority or agent must exist
def has_initiator (decl : StateDeclaration) : Prop :=
  decl.authority.isSome ∨ decl.agent.isSome

-- Well-formed state declaration
def well_formed (decl : StateDeclaration) : Prop :=
  has_valid_closure decl ∧
  has_object decl ∧
  has_initiator decl


/-- Exact type of the historical context-independence claim. -/
def ContextIndependence : Prop :=
  ∀ (decl1 decl2 : StateDeclaration),
    decl1.object.id = decl2.object.id ∧ decl1.closure.id = decl2.closure.id →
      (well_formed decl1 ↔ well_formed decl2)

def agentSign : StateSign := ⟨"a", .agent, .initial⟩
def objectSign : StateSign := ⟨"o", .object, .medial⟩
def closureSign : StateSign := ⟨"c", .closure, .final⟩
def validDecl : StateDeclaration := ⟨none, some agentSign, objectSign, none, closureSign⟩
def invalidDecl : StateDeclaration := ⟨none, none, objectSign, none, closureSign⟩

theorem valid_decl_wellformed : well_formed validDecl := by
  simp [well_formed, has_valid_closure, has_object, has_initiator, validDecl,
    objectSign, closureSign]

theorem invalid_decl_not_wellformed : ¬ well_formed invalidDecl := by
  simp [well_formed, has_valid_closure, has_object, has_initiator, invalidDecl,
    objectSign, closureSign]

/-- Counterexample to that implication, not to the empirical interpretation. -/
theorem exact_context_independence_refuted : ¬ ContextIndependence := by
  intro h
  exact invalid_decl_not_wellformed
    ((h validDecl invalidDecl ⟨rfl, rfl⟩).mp valid_decl_wellformed)

/-- The complete structural signature has three proposition slots, not two IDs. -/
def Signature (d : StateDeclaration) : Prop × Prop × Prop :=
  (has_valid_closure d, has_object d, has_initiator d)

theorem wellformed_signature (d e : StateDeclaration)
    (hc : has_valid_closure d ↔ has_valid_closure e)
    (ho : has_object d ↔ has_object e)
    (hi : has_initiator d ↔ has_initiator e) :
    well_formed d ↔ well_formed e := by
  unfold well_formed
  exact and_congr hc (and_congr ho hi)

/-- Concrete sufficient transport preserving the fields inspected by the definition. -/
theorem context_independence_repaired (d e : StateDeclaration)
    (hc : d.closure.component = e.closure.component)
    (hp : d.closure.position = e.closure.position)
    (ho : d.object.component = e.object.component)
    (ha : d.authority.isSome = e.authority.isSome)
    (hi : d.agent.isSome = e.agent.isSome) :
    well_formed d ↔ well_formed e := by
  unfold well_formed has_valid_closure has_object has_initiator
  rw [hc, hp, ho, ha, hi]

/-- A complete decision is possible independently of any corpus assumption. -/
instance (d : StateDeclaration) : Decidable (well_formed d) := by
  unfold well_formed has_valid_closure has_object has_initiator
  infer_instance

/-- A false structural inference can be repaired by checking precisely the missing
three predicates; identical IDs alone say nothing about these predicates. -/
theorem same_id_repair_complete (d e : StateDeclaration) (hd : well_formed d) :
    (well_formed d ↔ well_formed e) ↔
      has_valid_closure e ∧ has_object e ∧ has_initiator e := by
  change (well_formed d ↔ well_formed e) ↔ well_formed e
  exact ⟨fun h => h.mp hd, fun he => ⟨fun _ => he, fun _ => hd⟩⟩

/-- Unrestricted record constructors invalidate the three original universal
positional laws, without making any claim about observed inscriptions. -/
theorem position_law_refuted :
    ¬ ∀ s : StateSign, s.position = .initial →
      (s.component = .authority ∨ s.component = .agent) := by
  intro h
  have h' := h ⟨"x", .object, .initial⟩ rfl
  simp at h'

theorem closure_position_law_refuted :
    ¬ ∀ s : StateSign, s.component = .closure → s.position = .final := by
  intro h
  have h' := h ⟨"x", .closure, .initial⟩ rfl
  simp at h'

theorem object_position_law_refuted :
    ¬ ∀ s : StateSign, s.component = .object → s.position = .medial := by
  intro h
  have h' := h ⟨"x", .object, .final⟩ rfl
  simp at h'

end ATK.HarappanStateRepair

#print axioms ATK.HarappanStateRepair.valid_decl_wellformed
#print axioms ATK.HarappanStateRepair.invalid_decl_not_wellformed
#print axioms ATK.HarappanStateRepair.exact_context_independence_refuted
#print axioms ATK.HarappanStateRepair.wellformed_signature
#print axioms ATK.HarappanStateRepair.context_independence_repaired
#print axioms ATK.HarappanStateRepair.same_id_repair_complete
#print axioms ATK.HarappanStateRepair.position_law_refuted
#print axioms ATK.HarappanStateRepair.closure_position_law_refuted
#print axioms ATK.HarappanStateRepair.object_position_law_refuted
