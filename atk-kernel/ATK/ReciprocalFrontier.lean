import ATK.ContracaoDN
namespace ATK.ReciprocalFrontier
open ATK.Conditional.Riemann
theorem reciprocal_product (d : ℝ) (hd : d ≠ 0) : d * (1 / d) = 1 := by
  field_simp
theorem reciprocal_increment (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / b - 1 / a = (a - b) / (a * b) := by
  field_simp
  <;> ring
theorem reciprocal_nonneg_increment (a b : ℝ) (hb : 0 < b) (h : b ≤ a) :
    0 ≤ (a - b) / (a * b) :=
  div_nonneg (sub_nonneg.mpr h) (mul_nonneg (hb.le.trans h) hb.le)
theorem terminal_bridge (h : (⨅ N, DN N) = 0) : RiemannHypothesis :=
  ATK.BaezDuarteBridge.riemann_of_iInf_zero h
end ATK.ReciprocalFrontier
#print axioms ATK.ReciprocalFrontier.reciprocal_product
#print axioms ATK.ReciprocalFrontier.reciprocal_increment
#print axioms ATK.ReciprocalFrontier.reciprocal_nonneg_increment
#print axioms ATK.ReciprocalFrontier.terminal_bridge
