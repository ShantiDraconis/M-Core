import Mathlib
namespace ATK.ClassicalLogOrder
noncomputable def order (x d v : ℝ) : ℝ := -x * v / d
theorem order_power_model (x d p : ℝ) (hx : x ≠ 0) (hd : d ≠ 0) :
    order x d (-p * d / x) = p := by
  unfold order
  field_simp
  <;> ring
theorem order_product (x a b da db : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    order x (a*b) (da*b+a*db) = order x a da + order x b db := by
  unfold order
  field_simp
  <;> ring
theorem order_reciprocal (x a da : ℝ) (ha : a ≠ 0) :
    order x (1/a) (-da/a^2) = -order x a da := by
  unfold order
  field_simp
  <;> ring
theorem capture_model (a : ℝ) (ha : a ≠ 0) :
    1 - (a/2)/a = (1:ℝ)/2 := by
  field_simp
  <;> ring
end ATK.ClassicalLogOrder
