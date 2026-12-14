import Mathlib
namespace SD001PrecisionGate
structure Representation where
  value : ℝ
  form : String
  tolerance : ℝ
  error : ℝ
  tolerance_nonneg : 0 ≤ tolerance
  error_nonneg : 0 ≤ error

theorem exact_half : (1 / 2 : ℝ) = 0.5 := by norm_num

theorem safe_lower (x y e t : ℝ) (h : |x-y| ≤ e)
    (ht : t < y-e) : t < x := by
  have hh := (abs_le.mp h).1
  linarith

theorem safe_upper (x y e t : ℝ) (h : |x-y| ≤ e)
    (ht : y+e < t) : x < t := by
  have hh := (abs_le.mp h).2
  linarith

theorem exact_discrete (x y e d : ℝ) (h : |x-y| ≤ e)
    (ht : |y|+e < d) (gap : x ≠ 0 → d ≤ |x|) : x = 0 := by
  by_contra hn
  have hh : |x| ≤ |x-y| + |y| := by
    calc
      |x| = |(x-y)+y| := by ring_nf
      _ ≤ |x-y| + |y| := abs_add_le _ _
  linarith [gap hn]

theorem gate_sound (P W : Prop) (bridge : W → P) (witness : W) : P :=
  bridge witness

theorem no_witness_from_identity (P : Prop) : (P ↔ P) := Iff.rfl
end SD001PrecisionGate
#print axioms SD001PrecisionGate.exact_half
#print axioms SD001PrecisionGate.safe_lower
#print axioms SD001PrecisionGate.safe_upper
#print axioms SD001PrecisionGate.exact_discrete
#print axioms SD001PrecisionGate.gate_sound
#print axioms SD001PrecisionGate.no_witness_from_identity
