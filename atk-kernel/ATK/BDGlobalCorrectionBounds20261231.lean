import ATK.BDGlobalCorrection20261231

/-! A finite head computation can certify the sign of global cross-energy
and produce a rational correction with guaranteed full-series improvement.
The infinite tail has an explicit exact remainder bound. -/
namespace ATK.BDMobiusArithmetic

theorem reciprocalWeight_tail_bound (a : ℕ) (ha : 0 < a) :
    (∑' j : ℕ, reciprocalWeight (a+j)) ≤ 1/(a:ℝ) := by
  apply Real.tsum_le_of_sum_range_le (fun j => reciprocalWeight_nonneg _)
  intro m
  have h := reciprocal_block_weight a (a+m) ha (by omega)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  change (∑ j ∈ Finset.range m, reciprocalWeight (a+j)) = _ at h
  rw [h]
  exact sub_le_self _ (by positivity)

theorem reciprocalWeight_tail_summable (a : ℕ) (ha : 0 < a) :
    Summable (fun j : ℕ => reciprocalWeight (a+j)) := by
  apply summable_of_sum_range_le (c := 1/(a:ℝ)) (fun j => reciprocalWeight_nonneg _)
  intro m
  have h := reciprocal_block_weight a (a+m) ha (by omega)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  change (∑ j ∈ Finset.range m, reciprocalWeight (a+j)) = _ at h
  rw [h]
  exact sub_le_self _ (by positivity)

theorem squareWave_early_zero (N k : ℕ) (hk : k < N+1) :
    squareWave N k = 0 := by
  unfold squareWave
  rw [Nat.div_eq_of_lt hk]
  simp

theorem directionTerm_le_weight (N j : ℕ) :
    directionTerm N j ≤ reciprocalWeight (1+j) := by
  unfold directionTerm
  have hsq : squareWave N (1+j)^2 ≤ 1 := by
    nlinarith [squareWave_nonneg N (1+j), squareWave_le_one N (1+j),
      mul_nonneg (squareWave_nonneg N (1+j)) (sub_nonneg.mpr (squareWave_le_one N (1+j)))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (reciprocalWeight_nonneg (1+j))

theorem globalA_le (N : ℕ) :
    globalA N ≤ 1/((N:ℝ)+1) := by
  have hs := direction_summable N
  have he := hs.sum_add_tsum_nat_add N
  unfold globalA
  rw [← he]
  have hz : (∑ j ∈ Finset.range N, directionTerm N j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold directionTerm
    rw [squareWave_early_zero N (1+j) (by have := Finset.mem_range.mp hj; omega)]
    simp
  rw [hz,zero_add]
  have hs' : Summable (fun j : ℕ => directionTerm N (j+N)) :=
    (summable_nat_add_iff N).2 hs
  have hbound := reciprocalWeight_tail_bound (N+1) (by omega)
  have hsum := reciprocalWeight_tail_summable (N+1) (by omega)
  calc
    _ ≤ ∑' j : ℕ, reciprocalWeight (N+1+j) :=
      hs'.tsum_le_tsum (fun j => by
        have h := directionTerm_le_weight N (j+N)
        convert h using 2 <;> omega) hsum
    _ ≤ _ := by push_cast at hbound; exact hbound

noncomputable def crossHead (N m : ℕ) : ℝ := ∑ j ∈ Finset.range m, crossTerm N j

theorem crossTail_abs_bound (N m : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    |∑' j : ℕ, crossTerm N (j+m)| ≤ H/((m:ℝ)+1) := by
  have hsum : Summable (fun j : ℕ => crossTerm N (j+m)) :=
    (summable_nat_add_iff m).2 (cross_summable N)
  have hwt := reciprocalWeight_tail_summable (m+1) (by omega)
  have hnorm : ∀ j : ℕ, |crossTerm N (j+m)| ≤ H*reciprocalWeight (m+1+j) := by
    intro j
    unfold crossTerm
    rw [abs_mul,abs_mul,abs_of_nonneg (squareWave_nonneg _ _),
      abs_of_nonneg (reciprocalWeight_nonneg _)]
    have hI := corrected_period_bound N (1+(j+m)) H hper
    have h := mul_le_mul hI (squareWave_le_one N (1+(j+m))) (squareWave_nonneg _ _) hH
    rw [mul_one] at h
    have he : 1+(j+m) = m+1+j := by omega
    rw [← he]
    exact mul_le_mul_of_nonneg_right h (reciprocalWeight_nonneg _)
  have habs : Summable (fun j : ℕ => |crossTerm N (j+m)|) := by
    apply (hwt.mul_left H).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_abs]
    exact hnorm j
  calc
    _ ≤ ∑' j : ℕ, |crossTerm N (j+m)| := by
      have hn : Summable (fun j : ℕ => ‖crossTerm N (j+m)‖) := by
        simpa only [Real.norm_eq_abs] using habs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, H*reciprocalWeight (m+1+j) :=
      habs.tsum_le_tsum hnorm (hwt.mul_left H)
    _ = H*(∑' j : ℕ, reciprocalWeight (m+1+j)) := by rw [tsum_mul_left]
    _ ≤ H/((m:ℝ)+1) := by
      have h := reciprocalWeight_tail_bound (m+1) (by omega)
      push_cast at h
      rw [← mul_one_div H]
      exact mul_le_mul_of_nonneg_left h hH

theorem globalB_interval (N m : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    |globalB N-crossHead N m| ≤ H/((m:ℝ)+1) := by
  have h := (cross_summable N).sum_add_tsum_nat_add m
  unfold globalB crossHead
  rw [← h, add_sub_cancel_left]
  exact crossTail_abs_bound N m H hH hper

/-- If a positive lower bound b for the cross-energy is available, the
explicit correction v0−(N+1)b improves the entire infinite energy by at
least (N+1)b², not merely the first omitted block. -/
theorem guaranteed_global_descent (N : ℕ) (b : ℝ) (hb : 0 < b)
    (hB : b ≤ globalB N) :
    twoEnergy N (originalValue N-((N:ℝ)+1)*b) ≤
      baseEnergy N-((N:ℝ)+1)*b^2 := by
  rw [two_global_quadratic]
  have ha : 0 < (N:ℝ)+1 := by positivity
  have hs : globalA N ≤ 1/((N:ℝ)+1) := globalA_le N
  have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg (((N:ℝ)+1)*b))
  have he : (((N:ℝ)+1)*b)^2*(1/((N:ℝ)+1)) = ((N:ℝ)+1)*b^2 := by
    field_simp
  rw [he] at h1
  have h2 := mul_le_mul_of_nonpos_left hB (show 2*(-((N:ℝ)+1)*b) ≤ 0 by
    have : 0 ≤ ((N:ℝ)+1)*b := by positivity
    linarith)
  nlinarith

#print axioms reciprocalWeight_tail_bound
#print axioms reciprocalWeight_tail_summable
#print axioms globalA_le
#print axioms crossTail_abs_bound
#print axioms globalB_interval
#print axioms guaranteed_global_descent
end ATK.BDMobiusArithmetic
