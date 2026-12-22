import Mathlib
namespace MCNF
theorem quotient_path (c t : ℝ) (ht : t ≠ 0) : (c*t)/t = c := by
  field_simp
theorem idempotent_field (a : ℝ) : a*a = a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have hz : a*(a-1)=0 := by nlinarith [h]
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num
theorem residual_zero (b x : ℝ) : b-x=0 ↔ x=b := by
  constructor <;> intro h <;> linarith
theorem margin_interval (g d : ℝ) : g+d<1 ↔ d<1-g := by
  constructor <;> intro h <;> linarith
theorem constant_scale {U L : Type*} (s : L → U → U) (c : ℝ) :
    ∀ l u, (fun _ : U => c) (s l u) = (fun _ : U => c) u := by
  intros
  rfl
end MCNF
