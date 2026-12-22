import Mathlib
namespace PiTailClosure
def residual : List Int → Int
  | [] => 0
  | x :: xs => x + residual xs
def interaction (s : Int) : List Int → Int
  | [] => 0
  | d :: ds => 2*s*d + d^2 + interaction (s+d) ds
theorem telescoping (ds : List Int) (s : Int) :
    interaction s ds = (s + residual ds)^2 - s^2 := by
  induction ds generalizing s with
  | nil => simp [interaction, residual]
  | cons d ds ih =>
    simp only [interaction, residual, ih]
    ring
theorem closure (ds : List Int) (s : Int) (h : residual ds = 0) :
    interaction s ds = 0 := by
  rw [telescoping, h]
  ring
theorem nonmonotone_closed :
    residual [1, -1] = 0 ∧ (0 : Int)^2 < 1^2 := by decide
theorem unequal_counts_closed :
    residual [1, 1, -2] = 0 ∧ (2 : Nat) > 1 := by decide
theorem equal_energy_not_equal_state :
    (1 : Int)^2 = (-1)^2 ∧ (1 : Int) ≠ -1 := by decide
#print axioms telescoping
#print axioms closure
#print axioms nonmonotone_closed
#print axioms unequal_counts_closed
#print axioms equal_energy_not_equal_state
end PiTailClosure
