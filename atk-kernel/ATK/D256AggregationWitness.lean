import Mathlib
open scoped BigOperators
namespace ATK.D256AggregationWitness

theorem weighted_error (c x y e : ℝ) (h : |x-y| ≤ e) :
    c*x ≤ c*y + |c| * e := by
  have h₁ : c*(x-y) ≤ |c*(x-y)| := le_abs_self _
  rw [abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h (abs_nonneg c)
  linarith

theorem finite_aggregation {ι : Type*} (s : Finset ι)
    (c x y e : ι → ℝ) (h : ∀ i ∈ s, |x i-y i| ≤ e i) :
    (∑ i ∈ s, c i*x i) ≤
      (∑ i ∈ s, c i*y i) + ∑ i ∈ s, |c i| * e i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => weighted_error _ _ _ _ (h i hi)

theorem quadratic_aggregation {ι : Type*} (s : Finset ι)
    (c b bh β : ι → ℝ) (G Gh γ : ι → ι → ℝ)
    (hb : ∀ i ∈ s, |b i-bh i| ≤ β i)
    (hg : ∀ i ∈ s, ∀ j ∈ s, |G i j-Gh i j| ≤ γ i j) :
    1 + (∑ i ∈ s, (-2*c i)*b i) + (∑ i ∈ s, ∑ j ∈ s, (c i*c j)*G i j)
    ≤ 1 + (∑ i ∈ s, (-2*c i)*bh i) +
      (∑ i ∈ s, ∑ j ∈ s, (c i*c j)*Gh i j) +
      (∑ i ∈ s, |(-2*c i)| * β i) +
      (∑ i ∈ s, ∑ j ∈ s, |c i*c j| * γ i j) := by
  have hlin := finite_aggregation s (fun i => -2*c i) b bh β hb
  have hquad : (∑ i ∈ s, ∑ j ∈ s, (c i*c j)*G i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, (c i*c j)*Gh i j) +
      (∑ i ∈ s, ∑ j ∈ s, |c i*c j| * γ i j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      finite_aggregation s (fun j => c i*c j) (G i) (Gh i) (γ i) (hg i hi)
  linarith

end ATK.D256AggregationWitness
#print axioms ATK.D256AggregationWitness.weighted_error
#print axioms ATK.D256AggregationWitness.finite_aggregation
#print axioms ATK.D256AggregationWitness.quadratic_aggregation
