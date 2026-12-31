import Mathlib

/-! Finite exact Abel-summation bridge, developed 26 Dec 2026.
The historical HEAU code computed generic prefix sums of von Mangoldt weights.
The external PrimeError.lean uses a smoothed weighted sum. This bridge
converts the prefix object to that weighted expression exactly.
It proves no uniform error estimate and asserts no historical priority. -/
namespace ATK.HEAUWeightedPrefixBridge
open Finset

theorem weighted_prefix (a w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (∑ j ∈ range (i+1), a j) * (w i - w (i+1))) =
      ∑ j ∈ range N, a j * (w j - w N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := a), sum_range_succ]
    have hh :
        (∑ j ∈ range N, a j * (w j - w (N+1))) =
        (∑ j ∈ range N, a j * (w j - w N)) +
        (∑ j ∈ range N, a j) * (w N - w (N+1)) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      ring
    rw [hh]
    ring

theorem reciprocal_prefix (a : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (∑ j ∈ range (i+1), a j) *
      (1 / ((i : ℝ)+1) - 1 / ((i : ℝ)+2))) =
      ∑ j ∈ range N, a j * (1 / ((j : ℝ)+1) - 1 / ((N : ℝ)+1)) := by
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
    weighted_prefix a (fun i => 1 / ((i : ℝ)+1)) N

#print axioms weighted_prefix
#print axioms reciprocal_prefix
end ATK.HEAUWeightedPrefixBridge
