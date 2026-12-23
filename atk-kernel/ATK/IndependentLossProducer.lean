import ATK.BaezDuarteBridge
open Filter Topology
namespace ATK.IndependentLossProducer
open ATK.Conditional.Riemann
/-- Transfer an independently established divergent minorant to the actual residual. -/
theorem from_minorant (a : ℕ → ℝ)
    (hm : ∀ n, a n ≤ 1 - DN (n+1) / DN n)
    (hd : ∀ B : ℝ, ∃ N : ℕ, B < ∑ n ∈ Finset.range N, a n) :
    RiemannHypothesis := by
  apply ATK.BaezDuarteBridge.riemann_of_unbounded_relative_loss
  intro B
  obtain ⟨N, hN⟩ := hd B
  exact ⟨N, hN.trans_le (Finset.sum_le_sum fun n _ => hm n)⟩
/-- Exact rational telescoping minorant for a model, not the concrete DN. -/
theorem model_increment (n : ℕ) :
    1 - (1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) + 2) := by
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) + 2 ≠ 0 := by linarith
  field_simp [h1, h2] <;> ring
end ATK.IndependentLossProducer
#print axioms ATK.IndependentLossProducer.from_minorant
#print axioms ATK.IndependentLossProducer.model_increment
