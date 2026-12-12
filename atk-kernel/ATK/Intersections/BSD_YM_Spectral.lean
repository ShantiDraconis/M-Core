import Mathlib
namespace ATK.Intersections.BSDYM
theorem positive_gap_exclusion (m x : ℝ) (hm : 0 < m) (hx : m ≤ x) :
    x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm hx)
end ATK.Intersections.BSDYM
#print axioms ATK.Intersections.BSDYM.positive_gap_exclusion
