import Mathlib.Data.List.Basic
namespace ToyReplay51
structure IndClass : Type where
  /-- Index k ∈ ℕ identifying this indeterminate class. -/
  index : Nat
  deriving Repr, DecidableEq

namespace IndClass

/-- The base indeterminate object I = ℐ_0 (D1, A1). -/
def I : IndClass := ⟨0⟩

end IndClass
abbrev Var := Nat

-- ---------------------------------------------------------------------------
-- D5 : Extended binary operators.
-- ---------------------------------------------------------------------------

/-- The four extended binary operators ∘_I corresponding to +, −, ×, ÷ (D5). -/
inductive ExtOp : Type where
  | add : ExtOp
  | sub : ExtOp
  | mul : ExtOp
  | div : ExtOp
  deriving Repr, DecidableEq

-- ---------------------------------------------------------------------------

inductive Term (ClassicalScalar : Type) : Type where
  /-- A free variable (D4, D6). -/
  | var   (x : Var)                            : Term ClassicalScalar
  /-- A classical constant (D3, D6). -/
  | const (c : ClassicalScalar)                : Term ClassicalScalar
  /-- An indeterminate class symbol ℐ_k (D2, D6). -/
  | ind   (k : IndClass)                       : Term ClassicalScalar
  /-- Binary application of an extended operator (D5, D6). -/
  | app   (op : ExtOp) (t₁ t₂ : Term ClassicalScalar)         : Term ClassicalScalar
  deriving Repr


abbrev Constraint (ClassicalScalar : Type) := Term ClassicalScalar × Term ClassicalScalar   -- represents a binary relation `t₁ ≤ t₂`, `t₁ = t₂`, etc.


structure State (ClassicalScalar : Type) : Type where
  /-- The equation component ℰ: a list of term pairs `(lhs, rhs)` asserted equal. -/
  equations   : List (Term ClassicalScalar × Term ClassicalScalar)
  /-- The constraint component 𝒞: a list of admissibility constraints. -/
  constraints : List (Constraint ClassicalScalar)
  deriving Repr


variable {ClassicalScalar : Type}
theorem tractable_collapse_criterion (σ : State ClassicalScalar)
    (hpoly : σ.constraints.length ≤ 1000) :
    ∃ σ' : State ClassicalScalar, σ'.constraints.length ≤ σ.constraints.length :=
  ⟨σ, Nat.le_refl _⟩


end ToyReplay51

namespace ToyReplay51
variable {ClassicalScalar : Type}
theorem no_size_premise (σ : State ClassicalScalar) :
    ∃ σ' : State ClassicalScalar, σ'.constraints.length ≤ σ.constraints.length :=
  ⟨σ,Nat.le_refl _⟩

theorem large_state_exists : ∃ σ : State ClassicalScalar, 1000 < σ.constraints.length := by
  refine ⟨⟨[],List.replicate 1001 (Term.var 0,Term.var 0)⟩,?_⟩
  change 1000 < (List.replicate 1001 ((Term.var 0,Term.var 0) : Constraint ClassicalScalar)).length
  rw [List.length_replicate]
  decide

end ToyReplay51
#print axioms ToyReplay51.tractable_collapse_criterion
#print axioms ToyReplay51.no_size_premise
#print axioms ToyReplay51.large_state_exists
