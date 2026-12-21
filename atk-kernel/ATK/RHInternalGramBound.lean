import ATK.GramBaezDuarte
import ATK.RiemannConcrete

namespace ATK.RHInternalGramBound
open ATK.Conditional.Riemann ATK.GramBaezDuarte
open scoped Matrix

/-- Exact reduction: the uniform estimate is precisely a Gram energy estimate. -/
theorem uniform_iff_gram :
    UniformLogBound ↔
      ∃ K : ℝ, ∀ N : ℕ,
        1 - b N ⬝ᵥ ((G N)⁻¹ *ᵥ b N) ≤ K / Real.log ((N : ℝ) + 2) := by
  unfold UniformLogBound
  simp only [DN_eq_gram]

/-- An explicit prefix constant; it is not a uniform asymptotic bound. -/
theorem finite_prefix (M N : ℕ) (hNM : N ≤ M) :
    DN N ≤ Real.log ((M : ℝ) + 2) / Real.log ((N : ℝ) + 2) := by
  have hp : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by have h : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)
  have hcast : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hl : Real.log ((N : ℝ) + 2) ≤ Real.log ((M : ℝ) + 2) :=
    Real.strictMonoOn_log.monotoneOn
      (show (N : ℝ) + 2 ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by have h : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith))
      (show (M : ℝ) + 2 ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by have h : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith))
      (by linarith)
  calc
    DN N ≤ 1 := ATK.RiemannConcrete.DN_le_one N
    _ ≤ Real.log ((M : ℝ) + 2) / Real.log ((N : ℝ) + 2) := (le_div_iff₀ hp).2 (by simpa using hl)

end ATK.RHInternalGramBound

#print axioms ATK.RHInternalGramBound.uniform_iff_gram
#print axioms ATK.RHInternalGramBound.finite_prefix
