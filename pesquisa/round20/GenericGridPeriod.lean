import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

namespace ATK.D256Tail.GenericGridPeriod
open Finset

def grid1 (W : ℕ → ℕ → ℤ) (N k : ℕ) : ℤ :=
  ∑ h ∈ Finset.range N, W (h+1) k * (h+1:ℕ)

def grid0 (W : ℕ → ℕ → ℤ) (N k a : ℕ) : ℤ :=
  ∑ h ∈ Finset.range N, W (h+1) k * ((h+1)*a/k:ℕ)

/-- Exact period reduction, valid for signed weights (no positivity assumed). -/
theorem grid0_period (W : ℕ → ℕ → ℤ) (N k a : ℕ) (hk : 0 < k) :
    grid0 W N k (k+a) = grid1 W N k + grid0 W N k a := by
  unfold grid0 grid1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have hdiv : (h+1)*(k+a)/k = (h+1) + (h+1)*a/k := by
    rw [Nat.mul_add, Nat.mul_comm (h+1) k, Nat.mul_add_div hk]
  rw [hdiv, Nat.cast_add, mul_add]

theorem grid0_zero (W : ℕ → ℕ → ℤ) (N k : ℕ) :
    grid0 W N k 0 = 0 := by simp [grid0]

theorem grid0_base (W : ℕ → ℕ → ℤ) (N k : ℕ) (hk : 0 < k) :
    grid0 W N k k = grid1 W N k := by
  simpa [grid0_zero] using grid0_period W N k 0 hk

/-- An exact cache for a single period extends to the complete two-period grid.
This theorem does not assume that the particular 256-row cache is correct. -/
theorem two_period_cache (W : ℕ → ℕ → ℤ) (N k : ℕ) (hk : 0 < k)
    (A : ℤ) (B : ℕ → ℤ) (ha : A = grid1 W N k)
    (hb : ∀ a < k, B a = grid0 W N k a) :
    ∀ a < 2*k, (if a < k then B a else A+B (a-k)) = grid0 W N k a := by
  intro a h
  split
  · rename_i hlt
    exact hb a hlt
  · rename_i hn
    have hle : k ≤ a := by omega
    have hr : a-k < k := by omega
    rw [ha, hb (a-k) hr, ← grid0_period W N k (a-k) hk, Nat.add_sub_of_le hle]

#print axioms grid0_period
#print axioms grid0_zero
#print axioms grid0_base
#print axioms two_period_cache
end ATK.D256Tail.GenericGridPeriod
