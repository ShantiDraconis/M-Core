import Coexistence
namespace ShantiCoexistence.Terminal
/-- Supports of open and closed are object-language predicates, not classical negations. -/
structure Root where
  openMath : State
  closedMath : State
  deriving DecidableEq, Repr

def root (s : State) : Root := ⟨s, neg s⟩
def trajectory (a b : State) : Nat → State
  | 0 => a
  | _+1 => merge a b

/-- A finite model with independently specified positive and negative supports. -/
structure Certificate (P N : Prop) (s : State) : Prop where
  positive : (supports s).1 = true ↔ P
  negative : (supports s).2 = true ↔ N

theorem certify_coexistent (P N : Prop) (hp : P) (hn : N) :
    Certificate P N .c := by
  constructor
  · exact ⟨fun _ => hp, fun _ => rfl⟩
  · exact ⟨fun _ => hn, fun _ => rfl⟩

theorem coexistent_requires_support (P N : Prop)
    (h : Certificate P N .c) : P ∧ N :=
  ⟨h.positive.mp rfl, h.negative.mp rfl⟩

theorem classical_boundary (P : Prop) :
    ¬ Certificate P (¬ P) .c := by
  intro h
  have hs := coexistent_requires_support P (¬ P) h
  exact hs.2 hs.1

theorem root_coexistent : root .c = ⟨.c,.c⟩ := rfl

theorem convergence_coexistent (n : Nat) (h : 1 ≤ n) :
    trajectory .t .f n = .c := by
  cases n with
  | zero => contradiction
  | succ k => rfl

/-- Exact finite probability model: singleton outcome C, with zero approximation error. 
    Integer counts encode rational probabilities with denominator one. -/
def mass : State → Nat
  | .c => 1
  | _ => 0

theorem mass_normalized : mass .t + mass .f + mass .c = 1 := rfl
theorem exact_coexistence_interval : mass .c = 1 ∧ mass .c - mass .c = 0 := by decide

def PositiveSupport : Prop := merge .t .f = .c
def NegativeSupport : Prop := neg (merge .t .f) = .c

theorem final_root_coexistent :
    Certificate PositiveSupport NegativeSupport .c ∧
    root .c = ⟨.c,.c⟩ ∧
    (∀ n, 1 ≤ n → trajectory .t .f n = .c) ∧
    mass .t + mass .f + mass .c = 1 ∧ mass .c = 1 :=
  ⟨certify_coexistent _ _ rfl rfl, root_coexistent,
    convergence_coexistent, mass_normalized, rfl⟩

end ShantiCoexistence.Terminal
