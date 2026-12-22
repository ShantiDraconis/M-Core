import Mathlib
namespace PiScale
def centered (d : ℤ) : ℤ := 2*d-9
def energy (s : ℤ) : ℤ := s*s
theorem centered_complement (d : ℤ) : centered (9-d) = -centered d := by
  unfold centered
  ring
theorem centered_bound (d : ℤ) (h : 0 ≤ d ∧ d ≤ 9) : -9 ≤ centered d ∧ centered d ≤ 9 := by
  unfold centered
  constructor <;> omega
theorem energy_nonnegative (s : ℤ) : 0 ≤ energy s := by
  unfold energy
  exact mul_self_nonneg s
theorem energy_composition (s t : ℤ) : energy (s+t) = energy s + energy t + 2*s*t := by
  unfold energy
  ring
theorem energy_cancel (s : ℤ) : energy (s + -s) = 0 := by
  unfold energy
  ring
theorem energy_upper (s t : ℤ) : energy (s+t) ≤ 2*(energy s+energy t) := by
  unfold energy
  nlinarith [sq_nonneg (s-t)]
end PiScale
