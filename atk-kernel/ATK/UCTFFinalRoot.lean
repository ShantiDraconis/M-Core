import ATK.UCTF

namespace ATK.UCTFFinalRoot

def Closed (P : Fin 8 → Prop) : Prop := ∀ i, P i

theorem transport_closed (P Q : Fin 8 → Prop)
    (h : Closed P) (bridge : ∀ i, P i → Q i) : Closed Q :=
  fun i => bridge i (h i)

theorem open_obstruction (P : Fin 8 → Prop) (i : Fin 8)
    (h : ¬ P i) : ¬ Closed P :=
  fun all => h (all i)

theorem close_one (P : Fin 8 → Prop) (i : Fin 8)
    (witness : P i) (rest : ∀ j, j ≠ i → P j) : Closed P := by
  intro j
  by_cases h : j = i
  · subst j
    exact witness
  · exact rest j h

theorem closure_iff_no_counterexample (P : Fin 8 → Prop) :
    Closed P ↔ ¬ ∃ i, ¬ P i := by
  classical
  constructor
  · intro h hex
    obtain ⟨i, hi⟩ := hex
    exact hi (h i)
  · intro h i
    by_contra hi
    exact h ⟨i, hi⟩

#print axioms transport_closed
#print axioms open_obstruction
#print axioms close_one
#print axioms closure_iff_no_counterexample

end ATK.UCTFFinalRoot
