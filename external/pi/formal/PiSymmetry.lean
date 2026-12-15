import Mathlib
namespace PiSymmetry
def complement (B d : ℤ) : ℤ := B - 1 - d
def curvature (a b c : ℤ) : ℤ := c - 2*b + a
def third (a b c d : ℤ) : ℤ := d - 3*c + 3*b - a
theorem complement_involution (B d : ℤ) : complement B (complement B d) = d := by
  unfold complement
  ring
theorem complement_midpoint (B d : ℤ) : d + complement B d = B - 1 := by
  unfold complement
  ring
theorem curvature_complement (B a b c : ℤ) : curvature (complement B a) (complement B b) (complement B c) = - curvature a b c := by
  unfold curvature complement
  ring
theorem curvature_bound (a b c : ℤ) (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9) (hc : 0 ≤ c ∧ c ≤ 9) : -18 ≤ curvature a b c ∧ curvature a b c ≤ 18 := by
  unfold curvature
  constructor <;> omega
theorem third_bound (a b c d : ℤ) (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9) (hc : 0 ≤ c ∧ c ≤ 9) (hd : 0 ≤ d ∧ d ≤ 9) : -36 ≤ third a b c d ∧ third a b c d ≤ 36 := by
  unfold third
  constructor <;> omega
theorem zero_of_small_multiple (x m q : ℤ) (hm : 0 < m) (hl : -m < x) (hu : x < m) (he : x = m*q) : x = 0 := by
  by_cases h : q = 0
  · simp [h] at he
    exact he
  · rcases lt_or_gt_of_ne h with hn | hp
    · have hq : q ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hq (le_of_lt hm)
      nlinarith
    · have hq : 1 ≤ q := by omega
      have hh := mul_le_mul_of_nonneg_left hq (le_of_lt hm)
      nlinarith
end PiSymmetry
