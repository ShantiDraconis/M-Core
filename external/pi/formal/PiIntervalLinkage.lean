import Mathlib
import PiExactLinkage
namespace PiIntervalLinkage
open PiExactLinkage
theorem prefix_sandwich (L U x : ℝ) (n : ℕ)
    (hl : L ≤ x) (hu : x ≤ U)
    (he : decimalPrefix L n = decimalPrefix U n) : decimalPrefix x n = decimalPrefix L n := by
  have hp : 0 ≤ (10 : ℝ)^n := by positivity
  have h1 := Int.floor_mono (mul_le_mul_of_nonneg_left hl hp)
  have h2 := Int.floor_mono (mul_le_mul_of_nonneg_left hu hp)
  change decimalPrefix L n ≤ decimalPrefix x n at h1
  change decimalPrefix x n ≤ decimalPrefix U n at h2
  rw [← he] at h2
  exact le_antisymm h2 h1
theorem digit_sandwich (L U x : ℝ) (n : ℕ)
    (hl : L ≤ x) (hu : x ≤ U)
    (h0 : decimalPrefix L n = decimalPrefix U n)
    (h1 : decimalPrefix L (n+1) = decimalPrefix U (n+1)) :
    digit x n = digit L n := by
  unfold digit
  rw [prefix_sandwich L U x n hl hu h0,
      prefix_sandwich L U x (n+1) hl hu h1]
end PiIntervalLinkage
#print axioms PiIntervalLinkage.prefix_sandwich
#print axioms PiIntervalLinkage.digit_sandwich
