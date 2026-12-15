import Mathlib

/-!
# Certified truncations of π (new in M-Core)

From Mathlib's `Real.pi_gt_d6`, `Real.pi_lt_d6`, `Real.pi_gt_d20`, `Real.pi_lt_d20`:
`⌊10⁵π⌋ = 314159` and `⌊10²⁰π⌋ = 314159265358979323846`. The digit witnesses below are statements
about π itself (Z03, Z04, the first copy of Z06), not about an external digit file. Decimals past
position 20 (Z01 at 32, Z02 at 24, Z05 at 54, the copy of 592 at 61) are numeric evidence only.

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.PiTruncationCertified

open Real

theorem pi_trunc5 : ⌊(10:ℝ) ^ 5 * π⌋ = 314159 := by
  rw [Int.floor_eq_iff]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem pi_trunc20 : ⌊(10:ℝ) ^ 20 * π⌋ = 314159265358979323846 := by
  rw [Int.floor_eq_iff]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- Z04: decimals 1–3 of π are 1,4,1 and `(d₂−d₁)+(d₃−d₂) = 0` with `d₁ ≠ d₂`. -/
theorem pi_Z04_compensation :
    (⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 3 % 10 - ⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 4 % 10) +
      (⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 2 % 10 - ⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 3 % 10) = 0 ∧
    ⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 4 % 10 ≠ ⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 3 % 10 := by
  rw [pi_trunc5]
  norm_num

/-- Z03: decimals 3–5 of π are 1,5,9 and the second difference `d₅ − 2d₄ + d₃` is exactly 0. -/
theorem pi_Z03_curvature :
    ⌊(10:ℝ) ^ 5 * π⌋ % 10 - 2 * (⌊(10:ℝ) ^ 5 * π⌋ / 10 % 10) + ⌊(10:ℝ) ^ 5 * π⌋ / 10 ^ 2 % 10 = 0 := by
  rw [pi_trunc5]
  norm_num

/-- First copy of Z06: decimals 4–6 of π are 5,9,2. -/
theorem pi_Z06_first_592 :
    (⌊(10:ℝ) ^ 20 * π⌋ / 10 ^ 16 % 10, ⌊(10:ℝ) ^ 20 * π⌋ / 10 ^ 15 % 10,
      ⌊(10:ℝ) ^ 20 * π⌋ / 10 ^ 14 % 10) = (5, 9, 2) := by
  rw [pi_trunc20]
  norm_num

#print axioms pi_trunc5
#print axioms pi_trunc20
#print axioms pi_Z04_compensation
#print axioms pi_Z03_curvature
#print axioms pi_Z06_first_592

end ATK.PiDigest.PiTruncationCertified
