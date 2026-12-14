import Mathlib
namespace ATK.Closure.UniversalCore

def Closed {I : Type*} (P : I → Prop) : Prop := ∀ i, P i

theorem transport {I J : Type*} {P : I → Prop} {Q : J → Prop}
    (f : J → I) (h : ∀ j, P (f j) → Q j) :
    Closed P → Closed Q :=
  fun hp j => h j (hp (f j))

theorem equivalence {I : Type*} {P Q : I → Prop}
    (h : ∀ i, P i ↔ Q i) : Closed P ↔ Closed Q :=
  ⟨fun hp i => (h i).mp (hp i), fun hq i => (h i).mpr (hq i)⟩

theorem union_closed {I : Type*} (P Q : I → Prop) :
    Closed (fun i => P i ∧ Q i) ↔ Closed P ∧ Closed Q :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

def residual (x : ℝ) : ℝ := x^2 / (1+x^2)

theorem residual_zero (x : ℝ) : residual x = 0 ↔ x = 0 := by
  unfold residual
  have h : 1+x^2 ≠ 0 := ne_of_gt (by positivity)
  rw [div_eq_zero_iff]
  constructor
  · intro hz
    rcases hz with hz | hz
    · nlinarith
    · exact (h hz).elim
  · intro hz
    left
    simp [hz]

theorem two_axes_zero (x y : ℝ) :
    residual (x^2+y^2) = 0 ↔ x = 0 ∧ y = 0 := by
  rw [residual_zero]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem obstruction {I : Type*} {P : I → Prop} (i : I) (h : ¬ P i) :
    ¬ Closed P := fun hp => h (hp i)

end ATK.Closure.UniversalCore
#print axioms ATK.Closure.UniversalCore.transport
#print axioms ATK.Closure.UniversalCore.equivalence
#print axioms ATK.Closure.UniversalCore.union_closed
#print axioms ATK.Closure.UniversalCore.residual_zero
#print axioms ATK.Closure.UniversalCore.two_axes_zero
#print axioms ATK.Closure.UniversalCore.obstruction
