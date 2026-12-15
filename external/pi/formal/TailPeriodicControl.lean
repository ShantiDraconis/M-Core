import Mathlib
namespace TailPeriodicControl
def fibCentered (n : Nat) : Int :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 4 else 2
theorem fib_bound (n : Nat) : 0 ≤ fibCentered n ∧ fibCentered n ≤ 4 := by
  unfold fibCentered
  by_cases h : n % 3 = 0
  · simp [h]
  · by_cases h' : n % 3 = 1 <;> simp [h, h']
theorem fib_period (n : Nat) : fibCentered (n+3) = fibCentered n := by
  have h : (n+3)%3 = n%3 := by omega
  simp [fibCentered,h]
theorem telescoping_control (g : Nat → Int) (n : Nat) :
    (∑ k ∈ Finset.range n, (g (k+1)-g k)) = g n-g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
#print axioms fib_bound
#print axioms fib_period
#print axioms telescoping_control
end TailPeriodicControl
