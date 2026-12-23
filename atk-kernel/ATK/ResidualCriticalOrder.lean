import Mathlib
open scoped BigOperators
namespace ATK.ResidualCriticalOrder
theorem reconstruct (D a : ℕ → ℝ)
    (h : ∀ n, D (n+1) = D n * (1-a n)) (N : ℕ) :
    D N = D 0 * ∏ n ∈ Finset.range N, (1-a n) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, Finset.prod_range_succ]
    ring
theorem telescope (D : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (D n - D (n+1)) = D 0 - D N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
theorem capture_bound (D : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hf : ∀ n, L ≤ D n) (hm : ∀ n, D (n+1) ≤ D n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1-D (n+1)/D n) ≤ (D 0-D N)/L := by
  rw [← telescope D N, Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  have hp : 0 < D n := lt_of_lt_of_le hL (hf n)
  calc
    1-D (n+1)/D n = (D n-D (n+1))/D n := by field_simp; ring
    _ ≤ (D n-D (n+1))/L := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr (hm n)) hL (hf n)
end ATK.ResidualCriticalOrder
