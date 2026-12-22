import Mathlib
namespace PiScaleBounds
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i
theorem partial_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n+1) = partialSum a n + a n := by
  simp [partialSum, Finset.sum_range_succ]
theorem uniform_linear (a : ℕ → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C) (n : ℕ) :
    |partialSum a n| ≤ (n : ℝ)*C := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partial_succ]
    calc
      |partialSum a n + a n| ≤ |partialSum a n| + |a n| := abs_add _ _
      _ ≤ (n : ℝ)*C + C := add_le_add ih (h n)
      _ = ((n+1 : ℕ) : ℝ)*C := by push_cast; ring
theorem transport_bound (s t C D : ℝ) (hs : |s| ≤ C) (he : |t-s| ≤ D) :
    |t| ≤ C+D := by
  calc
    |t| = |s+(t-s)| := by ring_nf
    _ ≤ |s|+|t-s| := abs_add _ _
    _ ≤ C+D := add_le_add hs he
theorem energy_lower (s t : ℝ) : 0 ≤ (s-t)^2 := sq_nonneg _
theorem normalized_bound (s n C : ℝ) (hn : 0 < n) (h : s^2 ≤ C*n) :
    s^2/n ≤ C := (div_le_iff₀ hn).2 h
end PiScaleBounds
