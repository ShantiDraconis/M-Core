import Mathlib

/-!
# Truncation and tail dynamics (new in M-Core, from the pi-digest transcripts)

For a real `x` and `y = 10ⁿ x`: prefix `Pₙ = ⌊y⌋`, tail `Cₙ = fract y`, next digit `⌊10 Cₙ⌋`.
Laws covered: P01/TR01 reconstruction, P03 prefix extension, TR03 tail composition, P04/TR02 error bound.
They hold for every real `x`; with `x = π` they are the truncation laws quoted in the transcripts.

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.TruncationTailDynamics

/-- Prefix extension: `⌊10y⌋ = 10⌊y⌋ + ⌊10·fract y⌋`, i.e. `Pₙ₊₁ = 10 Pₙ + dₙ₊₁`. -/
theorem prefix_extension (y : ℝ) : ⌊10 * y⌋ = 10 * ⌊y⌋ + ⌊10 * Int.fract y⌋ := by
  have h : 10 * y = ((10 * ⌊y⌋ : ℤ) : ℝ) + 10 * Int.fract y := by
    push_cast
    linarith [Int.floor_add_fract y]
  rw [h, Int.floor_intCast_add]

/-- Tail composition: after `k` more digits the tail depends only on the current tail. -/
theorem tail_shift (x : ℝ) (k : ℕ) :
    Int.fract ((10:ℝ) ^ k * x) = Int.fract ((10:ℝ) ^ k * Int.fract x) := by
  have h : (10:ℝ) ^ k * x = (10:ℝ) ^ k * Int.fract x + ((10 ^ k * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    linear_combination (10:ℝ) ^ k * (Int.floor_add_fract x).symm
  rw [h, Int.fract_add_intCast]

/-- The next digit `⌊10·Cₙ⌋` lies in `{0,…,9}`. -/
theorem next_digit_range (x : ℝ) : 0 ≤ ⌊10 * Int.fract x⌋ ∧ ⌊10 * Int.fract x⌋ < 10 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · rw [Int.floor_lt]
    push_cast
    linarith

/-- Truncation error: `0 ≤ x − ⌊10ⁿx⌋/10ⁿ < 10⁻ⁿ`. Strict positivity for `x = π` needs irrationality
(open item TR02b in the ledger). -/
theorem trunc_error (x : ℝ) (n : ℕ) :
    0 ≤ x - ⌊(10:ℝ) ^ n * x⌋ / 10 ^ n ∧ x - ⌊(10:ℝ) ^ n * x⌋ / 10 ^ n < 1 / 10 ^ n := by
  have hp : (0:ℝ) < 10 ^ n := by positivity
  have e : x - ⌊(10:ℝ) ^ n * x⌋ / 10 ^ n = Int.fract ((10:ℝ) ^ n * x) / 10 ^ n := by
    rw [← Int.self_sub_floor, sub_div, mul_div_cancel_left₀ x hp.ne']
  rw [e]
  exact ⟨div_nonneg (Int.fract_nonneg _) hp.le, div_lt_div_of_pos_right (Int.fract_lt_one _) hp⟩

#print axioms prefix_extension
#print axioms tail_shift
#print axioms next_digit_range
#print axioms trunc_error

end ATK.PiDigest.TruncationTailDynamics
