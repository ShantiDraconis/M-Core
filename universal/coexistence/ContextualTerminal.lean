import CoexistentTerminal
namespace ShantiCoexistence.Terminal

inductive Context where
  | positive | negative | joint
  deriving DecidableEq, Repr

/-- Projection is a view; the underlying state is retained. -/
def project (s : State) (k : Context) : State :=
  match s, k with
  | .c, .positive => .t
  | .c, .negative => .f
  | s, _ => s

def Available (s v : State) : Prop := merge s v = s

theorem projection_available (s : State) (k : Context) :
    Available s (project s k) := by
  cases s <;> cases k <;> rfl

theorem projections_recover (s : State) :
    merge (project s .positive) (project s .negative) = s := by
  cases s <;> rfl

theorem contextual_views :
    project .c .positive = .t ∧ project .c .negative = .f ∧
    project .c .joint = .c := ⟨rfl, rfl, rfl⟩

/-- Utility belongs to the specified application, not to truth itself. -/
def Optimal (s v : State) (utility : State → Nat) : Prop :=
  Available s v ∧ ∀ w, Available s w → utility w ≤ utility v

theorem optimum_exists (s : State) (utility : State → Nat) :
    ∃ v, Optimal s v utility := by
  cases s with
  | t =>
    refine ⟨.t, rfl, ?_⟩
    intro w hw
    cases w <;> simp_all [Available, merge]
  | f =>
    refine ⟨.f, rfl, ?_⟩
    intro w hw
    cases w <;> simp_all [Available, merge]
  | c =>
    by_cases ht : utility .f ≤ utility .t
    · by_cases hc : utility .c ≤ utility .t
      · exact ⟨.t, rfl, fun w _ => by cases w <;> first | exact Nat.le_refl _ | exact ht | exact hc⟩
      · have h := Nat.le_of_lt (Nat.lt_of_not_ge hc)
        exact ⟨.c, rfl, fun w _ => by cases w <;> first | exact h | exact Nat.le_trans ht h | exact Nat.le_refl _⟩
    · have h := Nat.le_of_lt (Nat.lt_of_not_ge ht)
      by_cases hc : utility .c ≤ utility .f
      · exact ⟨.f, rfl, fun w _ => by cases w <;> first | exact h | exact Nat.le_refl _ | exact hc⟩
      · have h' := Nat.le_of_lt (Nat.lt_of_not_ge hc)
        exact ⟨.c, rfl, fun w _ => by cases w <;> first | exact Nat.le_trans h h' | exact h' | exact Nat.le_refl _⟩

theorem coexistent_dominates (s v : State) (utility : State → Nat)
    (h : Optimal .c v utility) :
    ∀ w, Available s w → utility w ≤ utility v := by
  intro w _
  exact h.2 w (by cases w <;> rfl)

theorem contextual_final_root :
    root .c = ⟨.c,.c⟩ ∧
    (∀ n, 1 ≤ n → trajectory .t .f n = .c) ∧
    (∀ k, Available .c (project .c k)) ∧
    (∀ utility : State → Nat, ∃ v, Optimal .c v utility) :=
  ⟨root_coexistent, convergence_coexistent, projection_available .c, optimum_exists .c⟩

end ShantiCoexistence.Terminal
