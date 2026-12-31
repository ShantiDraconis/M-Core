import ATK.SGD.BurnolBlock537

open Matrix
namespace ATK.SGD.BurnolBlock537

/-- A strictly positive lower spectral bound makes the converse loss bound
valid; no uniform conditioning is silently inferred from positivity. -/
theorem reverse_gain_from_lower_bound {κ : Type*} [Fintype κ]
    (y r : κ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hE : 0 ≤ y ⬝ᵥ r) (hlo : μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ r) :
    μ * (y ⬝ᵥ r) ≤ r ⬝ᵥ r := by
  have hrr : 0 ≤ r ⬝ᵥ r := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hCS : (y ⬝ᵥ r)^2 ≤ (y ⬝ᵥ y) * (r ⬝ᵥ r) := by
    simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y r
  rcases eq_or_lt_of_le hE with hz | hp
  · rw [← hz, mul_zero]; exact hrr
  · have hmul := mul_le_mul_of_nonneg_left hCS hμ.le
    have hmul' := mul_le_mul_of_nonneg_right hlo hrr
    have ht : μ * (y ⬝ᵥ r)^2 ≤ (y ⬝ᵥ r) * (r ⬝ᵥ r) := by
      linarith only [hmul, hmul']
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht]

/-- Actual Gram block: quantified lower Rayleigh bound, rather than an
arbitrary scalar, controls reverse T02. -/
theorem actual_block_reverse_gain (m n : ℕ) (μ : ℝ) (hμ : 0 < μ)
    (hlo : μ * (yblock m n ⬝ᵥ yblock m n) ≤
      yblock m n ⬝ᵥ (Sblock m n *ᵥ yblock m n)) :
    μ * (ATK.Conditional.Riemann.DN m - ATK.Conditional.Riemann.DN (m+n)) ≤
      rblock m n ⬝ᵥ rblock m n := by
  obtain ⟨hr, hE⟩ := exact_DN_block_Schur m n
  have hnonneg : 0 ≤ ATK.Conditional.Riemann.DN m - ATK.Conditional.Riemann.DN (m+n) :=
    sub_nonneg.mpr (ATK.RiemannConcrete.DN_antitone (Nat.le_add_right m n))
  rw [hr] at hlo
  rw [hE, hr] at hnonneg
  rw [hE, hr]
  exact reverse_gain_from_lower_bound _ _ μ hμ hnonneg hlo

#print axioms reverse_gain_from_lower_bound
#print axioms actual_block_reverse_gain
end ATK.SGD.BurnolBlock537
