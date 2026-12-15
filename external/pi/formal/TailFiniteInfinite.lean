import Mathlib
namespace TailFiniteInfinite
theorem invariant_extension (P : Nat → Prop)
    (base : P 0) (step : ∀ n, P n → P (n+1)) :
    ∀ n, P n := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact step n ih
theorem energy_extension (S a B : Nat → Int)
    (base : S 0 ^ 2 ≤ B 0)
    (recurrence : ∀ n, S (n+1) = S n + a n)
    (unit : ∀ n, a n ^ 2 = 1)
    (transport : ∀ n, S n ^ 2 ≤ B n →
      2*S n*a n+1 ≤ B (n+1)-S n^2) :
    ∀ n, S n ^ 2 ≤ B n := by
  apply invariant_extension (fun n => S n ^ 2 ≤ B n) base
  intro n hn
  have ht := transport n hn
  have hu := unit n
  rw [recurrence n]
  nlinarith
theorem finite_prefix_extension (P : Nat → Prop) (m : Nat)
    (finite : ∀ n ≤ m, P n)
    (step : ∀ n, m ≤ n → P n → P (n+1)) :
    ∀ n, P n := by
  intro n
  induction n with
  | zero => exact finite 0 (Nat.zero_le m)
  | succ n ih =>
    by_cases h : n+1 ≤ m
    · exact finite (n+1) h
    · exact step n (by omega) ih
def continuation (f : Nat → Int) (m : Nat) (c : Int) (n : Nat) : Int :=
  if n < m then f n else c
theorem same_prefix (f : Nat → Int) (m n : Nat) (h : n < m) :
    continuation f m 1 n = continuation f m (-1) n := by
  simp [continuation,h]
theorem opposite_tails (f : Nat → Int) (m n : Nat) (h : m ≤ n) :
    continuation f m 1 n = 1 ∧ continuation f m (-1) n = -1 := by
  simp [continuation,show ¬ n < m by omega]
#print axioms invariant_extension
#print axioms energy_extension
#print axioms finite_prefix_extension
#print axioms same_prefix
#print axioms opposite_tails
end TailFiniteInfinite
