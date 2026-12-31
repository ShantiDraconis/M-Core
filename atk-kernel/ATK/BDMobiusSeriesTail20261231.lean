import ATK.BDMobiusPeriod20261231
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace ATK.BDMobiusArithmetic

/-- Actual squared reciprocal-cell weight, not truncated residual. -/
noncomputable def cellWeight (N k : ℕ) : ℝ :=
    mobiusIntercept (corrected N) k ^ 2 / ((k:ℝ)*((k:ℝ)+1))

theorem cellWeight_nonneg (N k : ℕ) : 0 ≤ cellWeight N k := by
  unfold cellWeight
  positivity

theorem corrected_range_tail_bound (N a m : ℕ) (ha : 0 < a)
    (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    (∑ k ∈ Finset.range m, cellWeight N (a+k)) ≤ H^2/(a:ℝ) := by
  have hh := corrected_block_tail_bound N a (a+m) ha (by omega) H hH hper
  rw [Finset.sum_Ico_eq_sum_range] at hh
  rw [Nat.add_sub_cancel_left] at hh
  change (∑ k ∈ Finset.range m, cellWeight N (a+k)) ≤ _ at hh
  calc
    _ ≤ H^2 * (1/(a:ℝ) - 1/((a+m:ℕ):ℝ)) := hh
    _ ≤ H^2 * (1/(a:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sub_le_self (1/(a:ℝ)) (show 0 ≤ 1/((a+m:ℕ):ℝ) by positivity)) (sq_nonneg H)
    _ = H^2/(a:ℝ) := by ring

theorem corrected_tail_summable (N a : ℕ) (ha : 0 < a)
    (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    Summable (fun k : ℕ => cellWeight N (a+k)) :=
  summable_of_sum_range_le (fun k => cellWeight_nonneg N (a+k))
    (fun m => corrected_range_tail_bound N a m ha H hH hper)

theorem corrected_infinite_tail_bound (N a : ℕ) (ha : 0 < a)
    (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    (∑' k : ℕ, cellWeight N (a+k)) ≤ H^2/(a:ℝ) :=
  Real.tsum_le_of_sum_range_le (fun k => cellWeight_nonneg N (a+k))
    (fun m => corrected_range_tail_bound N a m ha H hH hper)

/-- An unconditional finite H (sum of absolute values on one period).
For sharper numerical bounds one can replace it by the finite maximum. -/
noncomputable def periodAbsSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (denominatorPeriod N), |mobiusIntercept (corrected N) j|

theorem periodAbsSum_nonneg (N : ℕ) : 0 ≤ periodAbsSum N := by
  unfold periodAbsSum
  exact Finset.sum_nonneg fun j hj => abs_nonneg _

theorem periodAbsSum_bound (N j : ℕ) (hj : j < denominatorPeriod N) :
    |mobiusIntercept (corrected N) j| ≤ periodAbsSum N := by
  unfold periodAbsSum
  exact Finset.single_le_sum (f := fun k => |mobiusIntercept (corrected N) k|)
    (fun i hi => abs_nonneg _) (Finset.mem_range.mpr hj)

theorem corrected_tail_summable_unconditional (N a : ℕ) (ha : 0 < a) :
    Summable (fun k : ℕ => cellWeight N (a+k)) :=
  corrected_tail_summable N a ha _ (periodAbsSum_nonneg N)
    (fun j hj => periodAbsSum_bound N j hj)

theorem corrected_infinite_tail_bound_unconditional (N a : ℕ) (ha : 0 < a) :
    (∑' k : ℕ, cellWeight N (a+k)) ≤ (periodAbsSum N)^2/(a:ℝ) :=
  corrected_infinite_tail_bound N a ha _ (periodAbsSum_nonneg N)
    (fun j hj => periodAbsSum_bound N j hj)

#print axioms cellWeight_nonneg
#print axioms corrected_range_tail_bound
#print axioms corrected_tail_summable
#print axioms corrected_infinite_tail_bound
#print axioms periodAbsSum_nonneg
#print axioms periodAbsSum_bound
#print axioms corrected_tail_summable_unconditional
#print axioms corrected_infinite_tail_bound_unconditional

end ATK.BDMobiusArithmetic
