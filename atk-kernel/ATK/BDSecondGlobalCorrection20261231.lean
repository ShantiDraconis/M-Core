import ATK.BDThreeCorrection20261231

namespace ATK.BDMobiusArithmetic

theorem two_intercept_abs_le (N k : ℕ) (v : ℝ) :
    |mobiusIntercept (twoCoeff N v) k| ≤
      periodAbsSum N + |v-originalValue N| := by
  rw [two_global_direction]
  calc
    _ ≤ |mobiusIntercept (corrected N) k| + |(v-originalValue N)*squareWave N k| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (squareWave_nonneg _ _)]
      have h := corrected_period_bound N k (periodAbsSum N)
        (fun j hj => periodAbsSum_bound N j hj)
      have hh := mul_le_mul_of_nonneg_left (squareWave_le_one N k) (abs_nonneg (v-originalValue N))
      rw [mul_one] at hh
      linarith

noncomputable def secondCrossTerm (N : ℕ) (v : ℝ) (j : ℕ) : ℝ :=
  mobiusIntercept (twoCoeff N v) (1+j) *
    squareWave (2*(N+1)-1) (1+j)*reciprocalWeight (1+j)

noncomputable def secondB (N : ℕ) (v : ℝ) : ℝ := ∑' j : ℕ, secondCrossTerm N v j

theorem secondCross_summable (N : ℕ) (v : ℝ) : Summable (secondCrossTerm N v) := by
  apply (reciprocalWeight_summable.mul_left (periodAbsSum N + |v-originalValue N|)).of_norm_bounded
  intro j
  unfold secondCrossTerm
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (squareWave_nonneg _ _),
    abs_of_nonneg (reciprocalWeight_nonneg _)]
  have h := mul_le_mul (two_intercept_abs_le N (1+j) v)
    (squareWave_le_one (2*(N+1)-1) (1+j))
    (squareWave_nonneg _ _) (add_nonneg (periodAbsSum_nonneg N) (abs_nonneg _))
  rw [mul_one] at h
  exact mul_le_mul_of_nonneg_right h (reciprocalWeight_nonneg _)

noncomputable def threeEnergy (N : ℕ) (v w : ℝ) : ℝ :=
  ∑' j : ℕ, mobiusIntercept (threeCoeff N v w) (1+j)^2*reciprocalWeight (1+j)

theorem three_energy_term (N j : ℕ) (v w : ℝ) :
    mobiusIntercept (threeCoeff N v w) (1+j)^2*reciprocalWeight (1+j) =
      mobiusIntercept (twoCoeff N v) (1+j)^2*reciprocalWeight (1+j) +
      2*w*secondCrossTerm N v j + w^2*directionTerm (2*(N+1)-1) j := by
  rw [three_intercept]
  unfold secondCrossTerm directionTerm
  ring

theorem three_energy_summable (N : ℕ) (v w : ℝ) :
    Summable (fun j : ℕ => mobiusIntercept (threeCoeff N v w) (1+j)^2*reciprocalWeight (1+j)) := by
  simp_rw [three_energy_term]
  exact ((two_global_summable N v).add
    ((secondCross_summable N v).mul_left (2*w))).add
    ((direction_summable (2*(N+1)-1)).mul_left (w^2))

theorem three_energy_quadratic (N : ℕ) (v w : ℝ) :
    threeEnergy N v w = twoEnergy N v + 2*w*secondB N v +
      w^2*globalA (2*(N+1)-1) := by
  unfold threeEnergy twoEnergy secondB globalA
  simp_rw [three_energy_term]
  have ha := two_global_summable N v
  have hb := (secondCross_summable N v).mul_left (2*w)
  have hc := (direction_summable (2*(N+1)-1)).mul_left (w^2)
  rw [Summable.tsum_add (ha.add hb) hc, Summable.tsum_add ha hb,
    tsum_mul_left,tsum_mul_left]

theorem secondA_exact (N : ℕ) :
    globalA (2*(N+1)-1) = Real.log 2/(2*((N:ℝ)+1)) := by
  rw [globalA_log_two,Nat.cast_sub (by omega : 1≤2*(N+1))]
  push_cast
  ring

noncomputable def secondOptimal (N : ℕ) (v : ℝ) : ℝ :=
  -secondB N v / globalA (2*(N+1)-1)

theorem secondOptimal_exact (N : ℕ) (v : ℝ) :
    secondOptimal N v = -(2*((N:ℝ)+1)*secondB N v)/Real.log 2 := by
  unfold secondOptimal
  rw [secondA_exact,div_div_eq_mul_div]
  ring

/-- Independently optimize the second correction across all reciprocal
cells, including the previously inactive even sectors. -/
theorem three_energy_optimal (N : ℕ) (v : ℝ) :
    threeEnergy N v (secondOptimal N v) =
      twoEnergy N v - secondB N v^2/globalA (2*(N+1)-1) := by
  rw [three_energy_quadratic]
  unfold secondOptimal
  have h := (globalA_pos (2*(N+1)-1)).ne'
  field_simp
  ring

open ATK.Conditional.Riemann ATK.BDGlobalNativeImprovement ATK.BDZeroSlopeNative

theorem native_three_eq (N : ℕ) (v w : ℝ) :
    residualSq (4*(N+1)) (threeCoeff N v w) = threeEnergy N v w := by
  rw [native_exact_series _ (three_harmonic N v w)]
  unfold threeEnergy reciprocalWeight
  apply tsum_congr
  intro j
  ring

theorem native_second_improvement_exact (N : ℕ) :
    residualSq (4*(N+1)) (threeCoeff N (optimalGlobal N) (secondOptimal N (optimalGlobal N))) =
      residualSq (N+1) (corrected N) - (((N:ℝ)+1)*globalB N^2)/Real.log 2 -
        (2*((N:ℝ)+1)*(secondB N (optimalGlobal N))^2)/Real.log 2 := by
  rw [native_three_eq,three_energy_optimal,← native_two_eq,
    native_improvement_log_two_exact,secondA_exact,div_div_eq_mul_div]
  ring

theorem native_DN_second_upper (N : ℕ) :
    DN (4*(N+1)) ≤
      residualSq (N+1) (corrected N) - (((N:ℝ)+1)*globalB N^2)/Real.log 2 -
        (2*((N:ℝ)+1)*(secondB N (optimalGlobal N))^2)/Real.log 2 := by
  rw [← native_second_improvement_exact]
  exact concrete_DN_le_residualSq _ _

#print axioms two_intercept_abs_le
#print axioms secondCross_summable
#print axioms three_energy_term
#print axioms three_energy_summable
#print axioms three_energy_quadratic
#print axioms secondA_exact
#print axioms secondOptimal_exact
#print axioms three_energy_optimal
#print axioms native_three_eq
#print axioms native_second_improvement_exact
#print axioms native_DN_second_upper
end ATK.BDMobiusArithmetic
