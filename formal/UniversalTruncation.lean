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
