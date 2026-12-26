import Mathlib
namespace ATK.UniversalFiberDomination
universe u v
variable {X : Type u} {Y : Type v}
def Fiber (p : X → Y) (r : X → ℝ) (y : Y) : Set ℝ :=
  {a | ∃ x, p x = y ∧ r x = a}
def Dominates (p : X → Y) (r : X → ℝ) : Prop :=
  ∃ F : Y → ℝ, ∀ x, r x ≤ F (p x)

theorem domination_iff (p : X → Y) (r : X → ℝ) :
    Dominates p r ↔ ∀ y, BddAbove (Fiber p r y) := by
  classical
  constructor
  · rintro ⟨F,hF⟩ y
    refine ⟨F y, ?_⟩
    rintro a ⟨x,hx,rfl⟩
    rw [← hx]
    exact hF x
  · intro h
    let F : Y → ℝ := fun y => Classical.choose (h y)
    refine ⟨F, fun x => ?_⟩
    exact Classical.choose_spec (h (p x)) ⟨x,rfl,rfl⟩

theorem unbounded_refutes (p : X → Y) (r : X → ℝ) (y : Y)
    (h : ¬ BddAbove (Fiber p r y)) : ¬ Dominates p r :=
  fun hd => h ((domination_iff p r).mp hd y)

theorem supremum_bound (p : X → Y) (r : X → ℝ)
    (h : ∀ y, BddAbove (Fiber p r y)) (x : X) :
    r x ≤ sSup (Fiber p r (p x)) :=
  le_csSup (h (p x)) ⟨x,rfl,rfl⟩

theorem supremum_optimal (p : X → Y) (r : X → ℝ)
    (F : Y → ℝ) (hF : ∀ x, r x ≤ F (p x))
    (y : Y) (hne : (Fiber p r y).Nonempty) :
    sSup (Fiber p r y) ≤ F y := by
  apply csSup_le hne
  rintro a ⟨x,hx,rfl⟩
  rw [← hx]
  exact hF x

theorem complement_not_equivalent (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have n : ¬ P := fun p => h.mp p p
  exact n (h.mpr n)

theorem collision_with_domination :
    ∃ (p : Bool → Unit) (r : Bool → ℝ),
      p false = p true ∧ r false ≠ r true ∧ Dominates p r := by
  refine ⟨fun _ => (), fun b => if b then 1 else 0, rfl, ?_, ?_⟩
  · norm_num
  · refine ⟨fun _ => 1, ?_⟩
    intro b
    cases b <;> norm_num

end ATK.UniversalFiberDomination
#print axioms ATK.UniversalFiberDomination.domination_iff
#print axioms ATK.UniversalFiberDomination.unbounded_refutes
#print axioms ATK.UniversalFiberDomination.supremum_bound
#print axioms ATK.UniversalFiberDomination.supremum_optimal
#print axioms ATK.UniversalFiberDomination.complement_not_equivalent
#print axioms ATK.UniversalFiberDomination.collision_with_domination
