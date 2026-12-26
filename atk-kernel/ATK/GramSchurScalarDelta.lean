import ATK.GramSchur

namespace ATK.GramSchurScalarDelta

/-- Scalar variational lower bound, without matrix inversion. -/
theorem variational_lower (q b a : ℝ) (ha : 0 < a)
    (hv : ∀ t : ℝ, 2 * t * b - t^2 * a ≤ q) :
    b^2 / a ≤ q := by
  have h := hv (b / a)
  have he : 2 * (b / a) * b - (b / a)^2 * a = b^2 / a := by
    field_simp
    <;> ring
  rw [he] at h
  exact h

/-- Replace a positive denominator by a uniform upper bound. -/
theorem uniform_lower (q b a K : ℝ) (ha : 0 < a)
    (hK : a ≤ K) (hq : b^2 / a ≤ q) :
    b^2 / K ≤ q := by
  have hk : 0 < K := lt_of_lt_of_le ha hK
  apply le_trans _ hq
  exact (div_le_div_iff₀ hk ha).2
    (mul_le_mul_of_nonneg_left hK (sq_nonneg b))

open ATK.Conditional.Riemann (DN)

/-- Use the existing block convergence theorem with an explicit lower gain. -/
theorem rh_of_gain_lower (K : ℕ → ℕ) (a : ℕ → ℝ)
    (hg : ∀ j, a j * DN (K j) ≤ DN (K j) - DN (K (j+1)))
    (hd : Filter.Tendsto (fun J => ∑ j ∈ Finset.range J, a j)
      Filter.atTop Filter.atTop) : RiemannHypothesis := by
  apply ATK.GramSchur.rh_de_minorante_blocos K a _ hd
  intro j
  nlinarith [hg j]

end ATK.GramSchurScalarDelta

#print axioms ATK.GramSchurScalarDelta.variational_lower
#print axioms ATK.GramSchurScalarDelta.uniform_lower
#print axioms ATK.GramSchurScalarDelta.rh_of_gain_lower
