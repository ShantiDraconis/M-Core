import Mathlib

namespace ShantiDraconis.Trabalho.UniversalNumericTower

-- Standard numeric tower, without claiming new results about its members.
theorem nat_int_injective (a b : ℕ) (h : (a : ℤ) = (b : ℤ)) : a = b := by
  exact_mod_cast h
theorem int_rat_injective (a b : ℤ) (h : (a : ℚ) = (b : ℚ)) : a = b := by
  exact_mod_cast h
theorem rat_real_injective (a b : ℚ) (h : (a : ℝ) = (b : ℝ)) : a = b := by
  exact_mod_cast h
theorem real_complex_injective (a b : ℝ) (h : (a : ℂ) = (b : ℂ)) : a = b := by
  exact_mod_cast h

theorem tower_nat_real_add (a b : ℕ) : ((a+b : ℕ) : ℝ) = (a : ℝ)+(b : ℝ) := by
  norm_cast
theorem tower_nat_real_mul (a b : ℕ) : ((a*b : ℕ) : ℝ) = (a : ℝ)*(b : ℝ) := by
  norm_cast
theorem complex_i_square : Complex.I * Complex.I = -1 := Complex.I_mul_I

def RationalClass (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r
def IrrationalClass (r : ℝ) : Prop := ¬ RationalClass r

theorem real_class_partition (r : ℝ) : RationalClass r ∨ IrrationalClass r :=
  Classical.em _
theorem real_class_disjoint (r : ℝ) (h : RationalClass r) : ¬ IrrationalClass r :=
  fun hn => hn h
theorem rational_embedded (q : ℚ) : RationalClass (q : ℝ) := ⟨q, rfl⟩

-- Typed real constants and magnitude.
theorem pi_positive : 0 < Real.pi := Real.pi_pos
theorem exp_zero_constant : Real.exp 0 = 1 := Real.exp_zero
theorem pi_nonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
theorem real_abs_nonnegative (x : ℝ) : 0 ≤ |x| := abs_nonneg x
theorem real_abs_triangle (x y : ℝ) : |x+y| ≤ |x|+|y| := abs_add_le x y

end ShantiDraconis.Trabalho.UniversalNumericTower
