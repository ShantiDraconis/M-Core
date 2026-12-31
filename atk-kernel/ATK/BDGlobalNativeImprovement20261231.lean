import ATK.BDZeroSlopeNative20261231
import ATK.BDGlobalCorrection20261231

open ATK.Conditional.Riemann ATK.BDMobiusArithmetic ATK.BDZeroSlopeNative
namespace ATK.BDGlobalNativeImprovement

theorem native_base_eq (N : ℕ) :
    residualSq (N+1) (corrected N) = baseEnergy N := by
  rw [native_exact_series _ (corrected_harmonic N)]
  rfl

theorem native_two_eq (N : ℕ) (v : ℝ) :
    residualSq (2*(N+1)) (twoCoeff N v) = twoEnergy N v := by
  rw [native_exact_series _ (two_harmonic N v)]
  unfold twoEnergy reciprocalWeight
  apply tsum_congr
  intro j
  ring

/-- Native L² energy improves by the exact global cross-energy square. -/
theorem native_improvement_exact (N : ℕ) :
    residualSq (2*(N+1)) (twoCoeff N (optimalGlobal N)) =
      residualSq (N+1) (corrected N) - globalB N^2/globalA N := by
  rw [native_two_eq, two_global_optimal_exact, native_base_eq]

theorem native_improvement_le (N : ℕ) :
    residualSq (2*(N+1)) (twoCoeff N (optimalGlobal N)) ≤
      residualSq (N+1) (corrected N) := by
  rw [native_improvement_exact]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (globalA_pos N).le)

/-- A new upper bound on the original variational distance using the
explicit global minimizer. The independent uniform asymptotic estimate
needed for RH is not assumed or asserted. -/
theorem DN_improved_upper (N : ℕ) :
    DN (2*(N+1)) ≤ residualSq (N+1) (corrected N) - globalB N^2/globalA N := by
  rw [← native_improvement_exact]
  exact concrete_DN_le_residualSq _ _

#print axioms native_base_eq
#print axioms native_two_eq
#print axioms native_improvement_exact
#print axioms native_improvement_le
#print axioms DN_improved_upper
end ATK.BDGlobalNativeImprovement
