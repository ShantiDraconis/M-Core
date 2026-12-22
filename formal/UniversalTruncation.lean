import Mathlib
namespace MCore.Truncation
structure Record (V : Type*) [AddCommGroup V] where
  original : V
  retained : V
  tolerance : ℝ
  tolerance_nonneg : 0 ≤ tolerance
def residual {V : Type*} [AddCommGroup V] (r : Record V) : V := r.original - r.retained
theorem recover {V : Type*} [AddCommGroup V] (r : Record V) :
    r.retained + residual r = r.original := by
  unfold residual
  abel
theorem exact_iff {V : Type*} [AddCommGroup V] (r : Record V) :
    residual r = 0 ↔ r.original = r.retained := by
  exact sub_eq_zero
end MCore.Truncation
#print axioms MCore.Truncation.recover
#print axioms MCore.Truncation.exact_iff

namespace MCore.Truncation
def error (r : Record ℝ) : ℝ := |residual r|
def admissible (r : Record ℝ) : Prop := error r ≤ r.tolerance
theorem error_nonneg (r : Record ℝ) : 0 ≤ error r := abs_nonneg _
theorem zero_error_iff (r : Record ℝ) : error r = 0 ↔ r.original = r.retained := by
  rw [error, abs_eq_zero, exact_iff]
theorem zero_tolerance_exact (r : Record ℝ) (h : r.tolerance = 0) :
    admissible r ↔ r.original = r.retained := by
  unfold admissible
  rw [h, ← zero_error_iff]
  exact ⟨fun h => le_antisymm h (error_nonneg r), fun h => le_of_eq h⟩
theorem accumulated_error (x y z : ℝ) :
    |x-z| ≤ |x-y| + |y-z| := by
  calc
    |x-z| = |(x-y)+(y-z)| := by congr 1 <;> ring
    _ ≤ |x-y| + |y-z| := abs_add_le _ _
end MCore.Truncation
#print axioms MCore.Truncation.error_nonneg
#print axioms MCore.Truncation.zero_error_iff
#print axioms MCore.Truncation.zero_tolerance_exact
#print axioms MCore.Truncation.accumulated_error

namespace MCore.Truncation
open Filter Topology
theorem tolerance_tendsto {X : Type*} [MetricSpace X]
    (x : X) (a : ℕ → X) (τ : ℕ → ℝ)
    (h : ∀ n, dist (a n) x ≤ τ n)
    (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : ∀ᶠ n in atTop, τ n < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  exact ⟨N, fun n hn => lt_of_le_of_lt (h n) (hN n hn)⟩
theorem tolerance_monotone (r : Record ℝ) (s : ℝ)
    (h : admissible r) (hs : r.tolerance ≤ s) :
    error r ≤ s := le_trans h hs
end MCore.Truncation
#print axioms MCore.Truncation.tolerance_tendsto
#print axioms MCore.Truncation.tolerance_monotone
