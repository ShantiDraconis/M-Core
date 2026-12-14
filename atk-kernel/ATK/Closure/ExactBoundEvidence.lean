import ATK.SD001DiscreteGap

namespace ATK.Closure.ExactBoundEvidence

noncomputable def residual (d : ℝ) : ℝ := d^2 / (1+d^2)

theorem residual_nonneg (d : ℝ) : 0 ≤ residual d := by
  unfold residual
  positivity

theorem residual_lt_one (d : ℝ) : residual d < 1 := by
  unfold residual
  apply (div_lt_iff₀ (by positivity : 0 < 1+d^2)).2
  linarith

theorem residual_complement (d : ℝ) :
    1 - residual d = 1 / (1+d^2) := by
  unfold residual
  have h : 1+d^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [h]
  <;> ring

theorem residual_threshold (m n : ℕ) :
    residual ((m : ℝ)-(n : ℝ)) < 1/2 ↔ m = n :=
  by simpa only [residual] using SD001DiscreteGap.rank_threshold m n

theorem residual_gap (m n : ℕ) (h : m ≠ n) :
    1/2 ≤ residual ((m : ℝ)-(n : ℝ)) :=
  le_of_not_gt (fun ht => h ((residual_threshold m n).mp ht))

theorem sharp_gap : residual 1 = 1/2 := by
  norm_num [residual]

end ATK.Closure.ExactBoundEvidence

#print axioms ATK.Closure.ExactBoundEvidence.residual_nonneg
#print axioms ATK.Closure.ExactBoundEvidence.residual_lt_one
#print axioms ATK.Closure.ExactBoundEvidence.residual_complement
#print axioms ATK.Closure.ExactBoundEvidence.residual_threshold
#print axioms ATK.Closure.ExactBoundEvidence.residual_gap
#print axioms ATK.Closure.ExactBoundEvidence.sharp_gap
