import Mathlib

namespace ShantiDraconis.WitnessBooks.BSD

theorem leading_coefficient_determines_sign
    {r : ℕ} {c ε : ℝ} (hc : c ≠ 0)
    (h : c = ε * (-1 : ℝ) ^ r * c) : ε = (-1 : ℝ) ^ r := by
  have hprod : ε * (-1 : ℝ) ^ r = 1 := by
    apply mul_right_cancel₀ hc
    simpa only [one_mul] using h.symm
  have hs : (-1 : ℝ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc
    ε = ε * ((-1 : ℝ) ^ r * (-1) ^ r) := by rw [hs, mul_one]
    _ = (ε * (-1 : ℝ) ^ r) * (-1) ^ r := by rw [mul_assoc]
    _ = (-1 : ℝ) ^ r := by rw [hprod, one_mul]

theorem negative_sign_requires_rank_three_or_more
    {r : ℕ} {c : ℝ} (hr : 2 ≤ r) (hc : c ≠ 0)
    (h : c = (-1 : ℝ) * (-1 : ℝ) ^ r * c) : 3 ≤ r := by
  have hsign := leading_coefficient_determines_sign hc h
  by_contra hbad
  have : r = 2 := by omega
  rw [this] at hsign
  norm_num at hsign

#print axioms leading_coefficient_determines_sign
#print axioms negative_sign_requires_rank_three_or_more
end ShantiDraconis.WitnessBooks.BSD
