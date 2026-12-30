import Mathlib
namespace ATK.ParametricFinitePairExtraction

def relation (i : Fin 11) (x w : ℂ) : ℂ :=
  ![x, x - 1, x - 2, w - 1, w + 1, w*x - 1, w - x, w*x - x - 1, w*x + w - x, -(w*x) + x - 1, w*x - w - x] i

def eliminant (x : ℂ) : ℂ := x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)

theorem pair_0_1 (x w : ℂ) (h1 : x = 0) (h2 : x - 1 = 0) : eliminant x = 0 := by
  have h : (1 : ℂ) = 0 := by
    linear_combination (1) * h1 - (1) * h2
  exact (one_ne_zero h).elim

#print axioms pair_0_1
theorem pair_0_2 (x w : ℂ) (h1 : x = 0) (h2 : x - 2 = 0) : eliminant x = 0 := by
  have h : (1 : ℂ) = 0 := by
    linear_combination (1/2) * h1 - (1/2) * h2
  exact (one_ne_zero h).elim

#print axioms pair_0_2
theorem pair_0_3 (x w : ℂ) (h1 : x = 0) (h2 : w - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_3
theorem pair_0_4 (x w : ℂ) (h1 : x = 0) (h2 : w + 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_4
theorem pair_0_5 (x w : ℂ) (h1 : x = 0) (h2 : w*x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_5
theorem pair_0_6 (x w : ℂ) (h1 : x = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_6
theorem pair_0_7 (x w : ℂ) (h1 : x = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_7
theorem pair_0_8 (x w : ℂ) (h1 : x = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_8
theorem pair_0_9 (x w : ℂ) (h1 : x = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_9
theorem pair_0_10 (x w : ℂ) (h1 : x = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_0_10
theorem pair_1_2 (x w : ℂ) (h1 : x - 1 = 0) (h2 : x - 2 = 0) : eliminant x = 0 := by
  have h : (1 : ℂ) = 0 := by
    linear_combination (1) * h1 - (1) * h2
  exact (one_ne_zero h).elim

#print axioms pair_1_2
theorem pair_1_3 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_3
theorem pair_1_4 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w + 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_4
theorem pair_1_5 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w*x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_5
theorem pair_1_6 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_6
theorem pair_1_7 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_7
theorem pair_1_8 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_8
theorem pair_1_9 (x w : ℂ) (h1 : x - 1 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_9
theorem pair_1_10 (x w : ℂ) (h1 : x - 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_1_10
theorem pair_2_3 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_3
theorem pair_2_4 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w + 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_4
theorem pair_2_5 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w*x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_5
theorem pair_2_6 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_6
theorem pair_2_7 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_7
theorem pair_2_8 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_8
theorem pair_2_9 (x w : ℂ) (h1 : x - 2 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_9
theorem pair_2_10 (x w : ℂ) (h1 : x - 2 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_2_10
theorem pair_3_4 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w + 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h2 - (x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h1

#print axioms pair_3_4
theorem pair_3_5 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w*x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x^2*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_5
theorem pair_3_6 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_6
theorem pair_3_7 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_7
theorem pair_3_8 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x*(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_8
theorem pair_3_9 (x w : ℂ) (h1 : w - 1 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_9
theorem pair_3_10 (x w : ℂ) (h1 : w - 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_3_10
theorem pair_4_5 (x w : ℂ) (h1 : w + 1 = 0) (h2 : w*x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x^2*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_5
theorem pair_4_6 (x w : ℂ) (h1 : w + 1 = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_6
theorem pair_4_7 (x w : ℂ) (h1 : w + 1 = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_7
theorem pair_4_8 (x w : ℂ) (h1 : w + 1 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_8
theorem pair_4_9 (x w : ℂ) (h1 : w + 1 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x - 1)*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_9
theorem pair_4_10 (x w : ℂ) (h1 : w + 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)^2*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_4_10
theorem pair_5_6 (x w : ℂ) (h1 : w*x - 1 = 0) (h2 : w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_5_6
theorem pair_5_7 (x w : ℂ) (h1 : w*x - 1 = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  have h : x^2 = 0 := by
    linear_combination (-x) * h2 - (-x) * h1
  have hx : x = 0 := by
    rw [pow_two] at h
    exact (mul_eq_zero.mp h).elim id id
  simp [eliminant, hx]

#print axioms pair_5_7
theorem pair_5_8 (x w : ℂ) (h1 : w*x - 1 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x + 1)) * h1

#print axioms pair_5_8
theorem pair_5_9 (x w : ℂ) (h1 : w*x - 1 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_5_9
theorem pair_5_10 (x w : ℂ) (h1 : w*x - 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)) * h2 - (-x*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)) * h1

#print axioms pair_5_10
theorem pair_6_7 (x w : ℂ) (h1 : w - x = 0) (h2 : w*x - x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x + 1)) * h2 - (x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x + 1)) * h1

#print axioms pair_6_7
theorem pair_6_8 (x w : ℂ) (h1 : w - x = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  have h : x^2 = 0 := by
    linear_combination (1) * h2 - (x + 1) * h1
  have hx : x = 0 := by
    rw [pow_two] at h
    exact (mul_eq_zero.mp h).elim id id
  simp [eliminant, hx]

#print axioms pair_6_8
theorem pair_6_9 (x w : ℂ) (h1 : w - x = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)) * h2 - (x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)) * h1

#print axioms pair_6_9
theorem pair_6_10 (x w : ℂ) (h1 : w - x = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination ((x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - ((x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_6_10
theorem pair_7_8 (x w : ℂ) (h1 : w*x - x - 1 = 0) (h2 : w*x + w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x*(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_7_8
theorem pair_7_9 (x w : ℂ) (h1 : w*x - x - 1 = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h2 - (x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h1

#print axioms pair_7_9
theorem pair_7_10 (x w : ℂ) (h1 : w*x - x - 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (-x*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_7_10
theorem pair_8_9 (x w : ℂ) (h1 : w*x + w - x = 0) (h2 : -(w*x) + x - 1 = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_8_9
theorem pair_8_10 (x w : ℂ) (h1 : w*x + w - x = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-(x - 2)*(x - 1)*(x + 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h2 - (-(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2) * h1

#print axioms pair_8_10
theorem pair_9_10 (x w : ℂ) (h1 : -(w*x) + x - 1 = 0) (h2 : w*x - w - x = 0) : eliminant x = 0 := by
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h2 - (x*(x - 2)*(x - 1)^2*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)) * h1

#print axioms pair_9_10

theorem all_distinct_pairs (i j : Fin 11) (hij : i < j) (x w : ℂ)
    (h1 : relation i x w = 0) (h2 : relation j x w = 0) : eliminant x = 0 := by
  fin_cases i <;> fin_cases j
  all_goals try norm_num at hij
  all_goals norm_num [relation] at h1 h2
  all_goals first | exact pair_0_1 x w h1 h2 | exact pair_0_2 x w h1 h2 | exact pair_0_3 x w h1 h2 | exact pair_0_4 x w h1 h2 | exact pair_0_5 x w h1 h2 | exact pair_0_6 x w h1 h2 | exact pair_0_7 x w h1 h2 | exact pair_0_8 x w h1 h2 | exact pair_0_9 x w h1 h2 | exact pair_0_10 x w h1 h2 | exact pair_1_2 x w h1 h2 | exact pair_1_3 x w h1 h2 | exact pair_1_4 x w h1 h2 | exact pair_1_5 x w h1 h2 | exact pair_1_6 x w h1 h2 | exact pair_1_7 x w h1 h2 | exact pair_1_8 x w h1 h2 | exact pair_1_9 x w h1 h2 | exact pair_1_10 x w h1 h2 | exact pair_2_3 x w h1 h2 | exact pair_2_4 x w h1 h2 | exact pair_2_5 x w h1 h2 | exact pair_2_6 x w h1 h2 | exact pair_2_7 x w h1 h2 | exact pair_2_8 x w h1 h2 | exact pair_2_9 x w h1 h2 | exact pair_2_10 x w h1 h2 | exact pair_3_4 x w h1 h2 | exact pair_3_5 x w h1 h2 | exact pair_3_6 x w h1 h2 | exact pair_3_7 x w h1 h2 | exact pair_3_8 x w h1 h2 | exact pair_3_9 x w h1 h2 | exact pair_3_10 x w h1 h2 | exact pair_4_5 x w h1 h2 | exact pair_4_6 x w h1 h2 | exact pair_4_7 x w h1 h2 | exact pair_4_8 x w h1 h2 | exact pair_4_9 x w h1 h2 | exact pair_4_10 x w h1 h2 | exact pair_5_6 x w h1 h2 | exact pair_5_7 x w h1 h2 | exact pair_5_8 x w h1 h2 | exact pair_5_9 x w h1 h2 | exact pair_5_10 x w h1 h2 | exact pair_6_7 x w h1 h2 | exact pair_6_8 x w h1 h2 | exact pair_6_9 x w h1 h2 | exact pair_6_10 x w h1 h2 | exact pair_7_8 x w h1 h2 | exact pair_7_9 x w h1 h2 | exact pair_7_10 x w h1 h2 | exact pair_8_9 x w h1 h2 | exact pair_8_10 x w h1 h2 | exact pair_9_10 x w h1 h2

#print axioms all_distinct_pairs
end ATK.ParametricFinitePairExtraction
