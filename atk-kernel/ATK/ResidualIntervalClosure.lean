import Mathlib

namespace Shanti.ResidualInterval

theorem positive_interval {a b L : ℝ}
    (hb : 0 ≤ b) (hm : a * b = 0)
    (hl : L ≤ a - b) (hp : 0 < L) : b = 0 := by
  have ha : 0 < a := by linarith
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt ha)

theorem negative_interval {a b U : ℝ}
    (ha : 0 ≤ a) (hm : a * b = 0)
    (hu : a - b ≤ U) (hn : U < 0) : a = 0 := by
  have hb : 0 < b := by linarith
  exact (mul_eq_zero.mp hm).resolve_right (ne_of_gt hb)

structure Bridge (P : Prop) where
  a : ℝ
  b : ℝ
  nonnegA : 0 ≤ a
  nonnegB : 0 ≤ b
  exclusive : a * b = 0
  positiveSound : a = 0 → P
  negativeSound : b = 0 → ¬ P

def extractPositive {P : Prop} (B : Bridge P) (U : ℝ)
    (hu : B.a - B.b ≤ U) (hn : U < 0) : P :=
  B.positiveSound (negative_interval B.nonnegA B.exclusive hu hn)

def extractNegative {P : Prop} (B : Bridge P) (L : ℝ)
    (hl : L ≤ B.a - B.b) (hp : 0 < L) : ¬ P :=
  B.negativeSound (positive_interval B.nonnegB B.exclusive hl hp)

#print axioms positive_interval
#print axioms negative_interval
#print axioms extractPositive
#print axioms extractNegative
end Shanti.ResidualInterval
