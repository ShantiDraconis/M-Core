import Mathlib
namespace PiExactLinkage
noncomputable def decimalPrefix (x : ℝ) (n : ℕ) : ℤ := ⌊(10 : ℝ)^n * x⌋
noncomputable def digit (x : ℝ) (n : ℕ) : ℤ := decimalPrefix x (n+1) - 10 * decimalPrefix x n
theorem reconstruction (x : ℝ) (n : ℕ) :
    decimalPrefix x (n+1) = 10 * decimalPrefix x n + digit x n := by
  unfold digit
  ring
theorem truncation_interval (x : ℝ) (n : ℕ) :
    (decimalPrefix x n : ℝ) ≤ (10 : ℝ)^n*x ∧
    (10 : ℝ)^n*x < (decimalPrefix x n : ℝ)+1 := by
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
theorem digit_range (x : ℝ) (n : ℕ) :
    0 ≤ digit x n ∧ digit x n < 10 := by
  have h := truncation_interval x n
  have j := truncation_interval x (n+1)
  rw [pow_succ] at j
  unfold digit
  constructor <;> by_contra hn <;> push_neg at hn
  · have hh : decimalPrefix x (n+1) ≤ 10 * decimalPrefix x n - 1 := by omega
    have hh' : (decimalPrefix x (n+1) : ℝ) ≤ 10 * (decimalPrefix x n : ℝ) - 1 := by exact_mod_cast hh
    nlinarith [h.1,j.2]
  · have hh : 10 * decimalPrefix x n + 10 ≤ decimalPrefix x (n+1) := by omega
    have hh' : 10 * (decimalPrefix x n : ℝ) + 10 ≤ (decimalPrefix x (n+1) : ℝ) := by exact_mod_cast hh
    nlinarith [h.2,j.1]
theorem pi_reconstruction (n : ℕ) :
    decimalPrefix Real.pi (n+1) = 10 * decimalPrefix Real.pi n + digit Real.pi n :=
  reconstruction _ _
theorem pi_digit_range (n : ℕ) : 0 ≤ digit Real.pi n ∧ digit Real.pi n < 10 :=
  digit_range _ _
end PiExactLinkage
#print axioms PiExactLinkage.reconstruction
#print axioms PiExactLinkage.truncation_interval
#print axioms PiExactLinkage.digit_range
#print axioms PiExactLinkage.pi_reconstruction
#print axioms PiExactLinkage.pi_digit_range
