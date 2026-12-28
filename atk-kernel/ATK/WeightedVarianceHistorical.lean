import ATK.ResidualVarianceDelta

-- Historical source: MC-RH-024, 2026-12-09,
-- ShantiDraconis/-m-core-mathematical-core commit
-- 0926feecbbd55ac8a8cd0ff5f6c38e109ae8319a.
-- Elementary identities only; asymptotic producer remains open.

open Finset
namespace ATK.WeightedVarianceHistorical

noncomputable def mass (s : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, w i

noncomputable def mean (s : Finset ℕ) (w f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / mass s w

theorem weighted_centered (s : Finset ℕ) (w f : ℕ → ℝ)
    (h : mass s w ≠ 0) :
    ∑ i ∈ s, w i * (f i - mean s w f) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ i ∈ s, w i * f i) - mass s w * mean s w f = 0
  unfold mean
  field_simp
  <;> ring

theorem energy_shift (s : Finset ℕ) (w f : ℕ → ℝ) (a c : ℝ)
    (h : ∑ i ∈ s, w i * (f i - a) = 0) :
    (∑ i ∈ s, w i * (f i - c)^2) =
      (∑ i ∈ s, w i * (f i - a)^2) + mass s w * (a-c)^2 := by
  calc
    _ = ∑ i ∈ s, (w i * (f i-a)^2 +
        2*(a-c)*(w i*(f i-a)) + w i*(a-c)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, h]
      unfold mass
      ring

theorem energy_mean (s : Finset ℕ) (w f : ℕ → ℝ)
    (h : mass s w ≠ 0) :
    (∑ i ∈ s, w i * (f i)^2) =
      (∑ i ∈ s, w i * (f i - mean s w f)^2) +
        mass s w * (mean s w f)^2 := by
  simpa using energy_shift s w f (mean s w f) 0
    (weighted_centered s w f h)

theorem mean_minimizes (s : Finset ℕ) (w f : ℕ → ℝ)
    (h : 0 < mass s w) (c : ℝ) :
    (∑ i ∈ s, w i * (f i - mean s w f)^2) ≤
      ∑ i ∈ s, w i * (f i - c)^2 := by
  rw [energy_shift s w f (mean s w f) c
    (weighted_centered s w f (ne_of_gt h))]
  have hn : 0 ≤ mass s w * (mean s w f - c)^2 := by positivity
  linarith

end ATK.WeightedVarianceHistorical
#print axioms ATK.WeightedVarianceHistorical.weighted_centered
#print axioms ATK.WeightedVarianceHistorical.energy_shift
#print axioms ATK.WeightedVarianceHistorical.energy_mean
#print axioms ATK.WeightedVarianceHistorical.mean_minimizes
