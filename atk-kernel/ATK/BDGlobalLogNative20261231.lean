import ATK.BDGlobalLogScale20261231

namespace ATK.BDMobiusArithmetic
open ATK.Conditional.Riemann ATK.BDGlobalNativeImprovement

theorem optimalGlobal_log_two (N : ℕ) :
    optimalGlobal N = originalValue N - ((N:ℝ)+1)*globalB N/Real.log 2 := by
  unfold optimalGlobal
  rw [globalA_log_two, div_div_eq_mul_div]
  ring

theorem native_improvement_log_two_exact (N : ℕ) :
    residualSq (2*(N+1)) (twoCoeff N (optimalGlobal N)) =
      residualSq (N+1) (corrected N) - ((N:ℝ)+1)*globalB N^2/Real.log 2 := by
  rw [native_improvement_exact, globalA_log_two, div_div_eq_mul_div]
  ring

/-- Irreducible contribution from a complete even block to the original
native L² residual, uniformly for every correction coefficient. -/
theorem native_even_block_floor (N q : ℕ) (v : ℝ) (hq : q%2=0) (hp : 0<q) :
    (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)), cellWeight N k) ≤
      residualSq (2*(N+1)) (twoCoeff N v) := by
  rw [native_two_eq]
  exact two_even_block_floor N q v hq hp

/-- An exact restriction: no part of the gain can consume the
uncontrolled even-block energy. This holds on the concrete native
residual and includes the original uncorrected full infinite tail. -/
theorem native_gain_even_block_ceiling (N q : ℕ) (hq : q%2=0) (hp : 0<q) :
    ((N:ℝ)+1)*globalB N^2/Real.log 2 ≤
      residualSq (N+1) (corrected N) -
      ∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)), cellWeight N k := by
  have h := native_even_block_floor N q (optimalGlobal N) hq hp
  rw [native_improvement_log_two_exact] at h
  linarith

#print axioms optimalGlobal_log_two
#print axioms native_improvement_log_two_exact
#print axioms native_even_block_floor
#print axioms native_gain_even_block_ceiling
end ATK.BDMobiusArithmetic
