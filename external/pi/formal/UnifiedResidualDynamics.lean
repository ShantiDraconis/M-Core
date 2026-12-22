import Mathlib
namespace UnifiedResidualDynamics
variable {X A : Type*} [AddCommGroup A]
def residual (T : X → X) (I : X → A) (x : X) := I (T x) - I x
theorem composition (T S : X → X) (I : X → A) (x : X) :
  residual (T ∘ S) I x = residual T I (S x) + residual S I x := by
  simp [residual, Function.comp_def]
theorem telescoping (f : ℕ → A) (n : ℕ) :
  ∑ k ∈ Finset.range n, (f (k+1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel
theorem stability (f : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (h : ∀ k < n, |f (k+1)-f k| ≤ B) :
    |f n-f 0| ≤ (n:ℝ)*B := by
  rw [← telescoping f n]
  calc
    |∑ k ∈ Finset.range n, (f (k+1)-f k)| ≤
        ∑ k ∈ Finset.range n, |f (k+1)-f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, B := Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)
    _ = (n:ℝ)*B := by simp
#print axioms composition
#print axioms telescoping
#print axioms stability
end UnifiedResidualDynamics
