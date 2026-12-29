import MCore.Real.P01FullVerifierMachine
import Mathlib.Tactic

namespace MCore.Real.P01VerifierBudgetComposition

-- Arithmetic bridge only: physical operation bounds must be proved separately.
theorem cubic_budget (n k c overhead work : Nat)
    (hk : k ≤ 2 * n)
    (ho : overhead ≤ c * (n + 1)^2)
    (hw : work ≤ k * (c * (n + 1)^2)) :
    overhead + work ≤ 3 * c * (n + 1)^3 := by
  have hm := Nat.mul_le_mul_right (c * (n + 1)^2) hk
  calc
    overhead + work ≤ c * (n + 1)^2 + (2 * n) * (c * (n + 1)^2) :=
      Nat.add_le_add ho (hw.trans hm)
    _ = (2 * n + 1) * (c * (n + 1)^2) := by ring
    _ ≤ (3 * (n + 1)) * (c * (n + 1)^2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 3 * c * (n + 1)^3 := by ring

theorem propagate {P C : Prop} (e : C ↔ P) (h : P) : C :=
  e.mpr h

theorem propagate_refutation {P C : Prop} (e : C ↔ P) (h : ¬ P) : ¬ C :=
  fun hc => h (e.mp hc)

#print axioms cubic_budget
#print axioms propagate
#print axioms propagate_refutation
end MCore.Real.P01VerifierBudgetComposition
