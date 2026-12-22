import Mathlib
namespace PiInteractionClosure
def total : List Int → Int
  | [] => 0
  | x :: xs => x + total xs
def pairs : List Int → Int
  | [] => 0
  | x :: xs => x * total xs + pairs xs
theorem exact_identity (xs : List Int) (h : ∀ x ∈ xs, x^2 = 1) :
    total xs ^ 2 = (xs.length : Int) + 2 * pairs xs := by
  induction xs with
  | nil => simp [total, pairs]
  | cons x xs ih =>
    have hx : x^2 = 1 := h x (by simp)
    have ht : ∀ y ∈ xs, y^2 = 1 := by
      intro y hy
      exact h y (by simp [hy])
    have he := ih ht
    simp only [total, pairs, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith
theorem bound_iff (xs : List Int) (h : ∀ x ∈ xs, x^2 = 1) (B : Int) :
    total xs ^ 2 ≤ B ↔ 2 * pairs xs ≤ B - (xs.length : Int) := by
  rw [exact_identity xs h]
  omega
#print axioms exact_identity
#print axioms bound_iff
end PiInteractionClosure
