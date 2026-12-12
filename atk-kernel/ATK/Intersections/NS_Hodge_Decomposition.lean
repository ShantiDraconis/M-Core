import Mathlib
namespace ATK.Intersections.NSHodge
theorem component_bound (a b c B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a+b+c ≤ B) : a ≤ B ∧ b ≤ B ∧ c ≤ B := by
  constructor
  · linarith
  constructor <;> linarith
end ATK.Intersections.NSHodge
#print axioms ATK.Intersections.NSHodge.component_bound
