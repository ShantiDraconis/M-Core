import Mathlib
namespace PiOrbitTransport
noncomputable def digit (x : ℝ) : ℤ := ⌊10*x⌋
noncomputable def orbit (x : ℝ) : ℝ := 10*x - digit x
theorem orbit_range (x : ℝ) : 0 ≤ orbit x ∧ orbit x < 1 := by
  unfold orbit digit
  constructor
  · linarith [Int.floor_le (10*x)]
  · linarith [Int.lt_floor_add_one (10*x)]
theorem digit_range (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    0 ≤ digit x ∧ digit x < 10 := by
  unfold digit
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · have h := Int.floor_le (10*x)
    have h' : (↑⌊10*x⌋ : ℝ) < 10 := by linarith
    exact_mod_cast h'
theorem reconstruction (x : ℝ) : 10*x = (digit x : ℝ) + orbit x := by
  unfold orbit
  ring
#print axioms orbit_range
#print axioms digit_range
#print axioms reconstruction
end PiOrbitTransport
