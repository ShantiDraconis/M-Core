import Mathlib
namespace MCore.F06
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def cancel (L : V →ₗ[ℝ] ℝ) (u w : V) : V := w - L w • u
theorem cancel_zero (L : V →ₗ[ℝ] ℝ) (u w : V) (h : L u = 1) :
    L (cancel L u w) = 0 := by
  simp [cancel, h]
theorem cancel_fixed (L : V →ₗ[ℝ] ℝ) (u w : V) (h : L w = 0) :
    cancel L u w = w := by simp [cancel, h]
theorem cancel_idempotent (L : V →ₗ[ℝ] ℝ) (u w : V) (h : L u = 1) :
    cancel L u (cancel L u w) = cancel L u w :=
  cancel_fixed L u _ (cancel_zero L u w h)
theorem cancel_range (L : V →ₗ[ℝ] ℝ) (u : V) (h : L u = 1) :
    Set.range (cancel L u) = {w | L w = 0} := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact cancel_zero L u v h
  · intro hw
    exact ⟨w, cancel_fixed L u w hw⟩
#print axioms cancel_zero
#print axioms cancel_fixed
#print axioms cancel_idempotent
#print axioms cancel_range
end MCore.F06
