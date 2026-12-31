import ATK.BDTwoCorrection20261231
import ATK.BDMobiusSeriesTail20261231
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Exact global optimization in the two-correction direction. The direction
is a square-wave on reciprocal cells, hence bounded. The full infinite
series, including every unobserved cell, is optimized rather than just the
first omitted block. -/
namespace ATK.BDMobiusArithmetic

noncomputable def originalValue (N : ℕ) : ℝ := ((N:ℝ)+1)*muHarmonic N
noncomputable def squareWave (N k : ℕ) : ℝ := (((k/(N+1))%2:ℕ):ℝ)

theorem squareWave_nonneg (N k : ℕ) : 0 ≤ squareWave N k := by
  unfold squareWave
  positivity

theorem squareWave_le_one (N k : ℕ) : squareWave N k ≤ 1 := by
  unfold squareWave
  exact_mod_cast (show (k/(N+1))%2 ≤ 1 by have := Nat.mod_lt (k/(N+1)) (by decide : 0<2); omega)

theorem squareWave_at_start (N : ℕ) : squareWave N (N+1) = 1 := by
  unfold squareWave
  rw [Nat.div_self (by omega : 0<N+1)]
  norm_num

theorem squareWave_floor (N k : ℕ) :
    ((k/(N+1):ℕ):ℝ)-2*((k/(2*(N+1)):ℕ):ℝ) = squareWave N k := by
  have h := Nat.mod_add_div (k/(N+1)) 2
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm (N+1) 2] at h
  have hr : (((k/(N+1))%2:ℕ):ℝ)+2*((k/(2*(N+1)):ℕ):ℝ) =
      ((k/(N+1):ℕ):ℝ) := by exact_mod_cast h
  unfold squareWave
  linarith

/-- Exact affine dependence on the free correction; the distant
compensation changes the earlier candidate only on the square-wave. -/
theorem two_global_direction (N k : ℕ) (v : ℝ) :
    mobiusIntercept (twoCoeff N v) k =
      mobiusIntercept (corrected N) k + (v-originalValue N)*squareWave N k := by
  rw [two_intercept, corrected_intercept, ← squareWave_floor]
  unfold originalValue distantValue
  ring

theorem reciprocalWeight_nonneg (k : ℕ) : 0 ≤ reciprocalWeight k := by
  unfold reciprocalWeight
  positivity

theorem reciprocalWeight_pos {k : ℕ} (hk : 0 < k) : 0 < reciprocalWeight k := by
  unfold reciprocalWeight
  positivity

theorem reciprocalWeight_summable : Summable (fun j : ℕ => reciprocalWeight (1+j)) := by
  apply summable_of_sum_range_le (c := 1) (fun j => reciprocalWeight_nonneg _)
  intro m
  have h := reciprocal_block_weight 1 (1+m) (by decide) (by omega)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  change (∑ j ∈ Finset.range m, reciprocalWeight (1+j)) = _ at h
  rw [h]
  norm_num
  positivity

noncomputable def crossTerm (N j : ℕ) : ℝ :=
    mobiusIntercept (corrected N) (1+j) * squareWave N (1+j)*reciprocalWeight (1+j)
noncomputable def directionTerm (N j : ℕ) : ℝ :=
    squareWave N (1+j)^2 * reciprocalWeight (1+j)

theorem cross_summable (N : ℕ) : Summable (crossTerm N) := by
  apply (reciprocalWeight_summable.mul_left (periodAbsSum N)).of_norm_bounded
  intro j
  unfold crossTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (squareWave_nonneg _ _),
    abs_of_nonneg (reciprocalWeight_nonneg _)]
  have hI := corrected_period_bound N (1+j) (periodAbsSum N)
    (fun j hj => periodAbsSum_bound N j hj)
  have h := mul_le_mul hI (squareWave_le_one N (1+j)) (squareWave_nonneg _ _)
    (periodAbsSum_nonneg N)
  rw [mul_one] at h
  exact mul_le_mul_of_nonneg_right h (reciprocalWeight_nonneg _)

theorem direction_summable (N : ℕ) : Summable (directionTerm N) := by
  apply reciprocalWeight_summable.of_norm_bounded
  intro j
  unfold directionTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _))]
  have hsq : squareWave N (1+j)^2 ≤ 1 := by
    nlinarith [squareWave_nonneg N (1+j), squareWave_le_one N (1+j),
      mul_nonneg (squareWave_nonneg N (1+j)) (sub_nonneg.mpr (squareWave_le_one N (1+j)))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (reciprocalWeight_nonneg (1+j))

noncomputable def globalA (N : ℕ) : ℝ := ∑' j : ℕ, directionTerm N j
noncomputable def globalB (N : ℕ) : ℝ := ∑' j : ℕ, crossTerm N j
noncomputable def baseEnergy (N : ℕ) : ℝ := ∑' j : ℕ, cellWeight N (1+j)
noncomputable def twoEnergy (N : ℕ) (v : ℝ) : ℝ :=
    ∑' j : ℕ, mobiusIntercept (twoCoeff N v) (1+j)^2 * reciprocalWeight (1+j)

theorem globalA_pos (N : ℕ) : 0 < globalA N := by
  apply (direction_summable N).tsum_pos (fun j => mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _)) N
  unfold directionTerm
  rw [show 1+N = N+1 by omega, squareWave_at_start]
  simpa using reciprocalWeight_pos (k := N+1) (by omega)

theorem two_global_term (N j : ℕ) (v : ℝ) :
    mobiusIntercept (twoCoeff N v) (1+j)^2*reciprocalWeight (1+j) =
      cellWeight N (1+j) + 2*(v-originalValue N)*crossTerm N j +
      (v-originalValue N)^2*directionTerm N j := by
  rw [two_global_direction]
  unfold cellWeight crossTerm directionTerm reciprocalWeight
  ring

theorem two_global_summable (N : ℕ) (v : ℝ) :
    Summable (fun j : ℕ => mobiusIntercept (twoCoeff N v) (1+j)^2*reciprocalWeight (1+j)) := by
  simp_rw [two_global_term]
  exact ((corrected_tail_summable_unconditional N 1 (by decide)).add
    ((cross_summable N).mul_left (2*(v-originalValue N)))).add
    ((direction_summable N).mul_left ((v-originalValue N)^2))

theorem two_global_quadratic (N : ℕ) (v : ℝ) :
    twoEnergy N v = baseEnergy N + 2*(v-originalValue N)*globalB N +
      (v-originalValue N)^2*globalA N := by
  unfold twoEnergy baseEnergy globalA globalB
  simp_rw [two_global_term]
  have hb := corrected_tail_summable_unconditional N 1 (by decide)
  have hc := (cross_summable N).mul_left (2*(v-originalValue N))
  have hd := (direction_summable N).mul_left ((v-originalValue N)^2)
  rw [Summable.tsum_add (hb.add hc) hd, Summable.tsum_add hb hc,
      tsum_mul_left, tsum_mul_left]

noncomputable def optimalGlobal (N : ℕ) : ℝ :=
    originalValue N - globalB N/globalA N

/-- Completed-square exact objective for all real corrections. -/
theorem two_global_complete_square (N : ℕ) (v : ℝ) :
    twoEnergy N v = baseEnergy N - (globalB N)^2/globalA N +
      globalA N*(v-optimalGlobal N)^2 := by
  rw [two_global_quadratic]
  unfold optimalGlobal
  have h := (globalA_pos N).ne'
  field_simp
  ring

theorem two_global_optimal_exact (N : ℕ) :
    twoEnergy N (optimalGlobal N) = baseEnergy N - (globalB N)^2/globalA N := by
  rw [two_global_complete_square]
  simp

theorem two_global_optimal_le_base (N : ℕ) :
    twoEnergy N (optimalGlobal N) ≤ baseEnergy N := by
  rw [two_global_optimal_exact]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (globalA_pos N).le)

theorem two_global_strict_improvement (N : ℕ) (h : globalB N ≠ 0) :
    twoEnergy N (optimalGlobal N) < baseEnergy N := by
  rw [two_global_optimal_exact]
  exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero h) (globalA_pos N))

theorem two_global_minimizer (N : ℕ) (v : ℝ) :
    twoEnergy N (optimalGlobal N) ≤ twoEnergy N v := by
  rw [two_global_optimal_exact, two_global_complete_square]
  exact le_add_of_nonneg_right (mul_nonneg (globalA_pos N).le (sq_nonneg _))

theorem two_global_minimizer_unique (N : ℕ) (v : ℝ)
    (h : twoEnergy N v = twoEnergy N (optimalGlobal N)) :
    v = optimalGlobal N := by
  rw [two_global_complete_square, two_global_optimal_exact] at h
  have hz : globalA N*(v-optimalGlobal N)^2 = 0 := by linarith
  have hsq := (mul_eq_zero.mp hz).resolve_left (globalA_pos N).ne'
  nlinarith

#print axioms squareWave_floor
#print axioms two_global_direction
#print axioms reciprocalWeight_summable
#print axioms cross_summable
#print axioms direction_summable
#print axioms globalA_pos
#print axioms two_global_term
#print axioms two_global_summable
#print axioms two_global_quadratic
#print axioms two_global_complete_square
#print axioms two_global_optimal_exact
#print axioms two_global_optimal_le_base
#print axioms two_global_strict_improvement
#print axioms two_global_minimizer
#print axioms two_global_minimizer_unique
end ATK.BDMobiusArithmetic
