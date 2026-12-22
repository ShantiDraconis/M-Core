namespace ShantiCoexistence

inductive State where
  | t | f | c
  deriving DecidableEq, Repr

def neg : State → State
  | .t => .f
  | .f => .t
  | .c => .c

def conj : State → State → State
  | .f, _ | _, .f => .f
  | .t, x | x, .t => x
  | .c, .c => .c

def disj : State → State → State
  | .t, _ | _, .t => .t
  | .f, x | x, .f => x
  | .c, .c => .c

def designated : State → Bool
  | .f => false
  | _ => true

theorem neg_involutive (x : State) : neg (neg x) = x := by
  cases x <;> rfl

theorem coexistence_fixed : neg .c = .c := rfl

theorem de_morgan (x y : State) :
    neg (conj x y) = disj (neg x) (neg y) := by
  cases x <;> cases y <;> rfl

theorem non_explosion_witness :
    designated .c = true ∧ designated (neg .c) = true ∧
    designated .f = false := by decide

inductive Frontier where
  | riemann | yangMills | navierStokes | pVsNP | hodge | bsd | beal
  deriving DecidableEq, Repr

-- Internal scenario assignment, not a valuation of classical propositions.
def researchState (_ : Frontier) : State := .c

theorem all_frontiers_coexistent (p : Frontier) :
    researchState p = .c := rfl

theorem frontier_negation_fixed (p : Frontier) :
    neg (researchState p) = researchState p := rfl

end ShantiCoexistence
