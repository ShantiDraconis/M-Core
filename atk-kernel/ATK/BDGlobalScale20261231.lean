import ATK.BDGlobalCorrectionBounds20261231
import ATK.BDGlobalNativeImprovement20261231

namespace ATK.BDMobiusArithmetic

/-- The correction direction is constant on every full reciprocal block,
including the inactive even blocks. -/
theorem squareWave_on_block (N q k : ℕ) (h0 : q*(N+1) ≤ k)
    (h1 : k < (q+1)*(N+1)) :
    squareWave N k = ((q%2:ℕ):ℝ) := by
  unfold squareWave
  rw [Nat.div_eq_of_lt_le h0 h1]

theorem direction_block_exact (N q : ℕ) (hq : 0<q) :
    (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
      squareWave N k^2*reciprocalWeight k) =
    ((q%2:ℕ):ℝ)^2 * (1/(q:ℝ)-1/((q:ℝ)+1))/((N:ℝ)+1) := by
  have h := reciprocal_block_weight (q*(N+1)) ((q+1)*(N+1))
    (by positivity) (by nlinarith)
  change (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)), reciprocalWeight k) = _ at h
  have ht : (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
      squareWave N k^2*reciprocalWeight k) =
      ∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
        ((q%2:ℕ):ℝ)^2*reciprocalWeight k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [squareWave_on_block N q k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
  rw [ht, ← Finset.mul_sum, h]
  push_cast
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hq1 : (q:ℝ)+1 ≠ 0 := by positivity
  have hN : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- Finite sums on contiguous reciprocal cells, directly in the same
indexing as the native global energy. -/
theorem direction_prefix_blocks (N m : ℕ) :
    (∑ j ∈ Finset.range ((m+1)*(N+1)-1), directionTerm N j) =
    (∑ q ∈ Finset.range m, (((q+1)%2:ℕ):ℝ)^2 *
      (1/((q:ℝ)+1)-1/((q:ℝ)+2)))/((N:ℝ)+1) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, one_mul, Nat.add_sub_cancel, Finset.range_zero,
      Finset.sum_empty, zero_div]
    apply Finset.sum_eq_zero
    intro j hj
    unfold directionTerm
    rw [squareWave_early_zero _ _ (by have := Finset.mem_range.mp hj; omega)]
    ring
  | succ m ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (show (m+1)*(N+1)-1 ≤ (m+1+1)*(N+1)-1 from Nat.sub_le_sub_right (Nat.mul_le_mul_right (N+1) (by omega)) 1),
      ih, Finset.sum_range_succ, add_div]
    congr 1
    have he : (∑ j ∈ Finset.Ico ((m+1)*(N+1)-1) ((m+1+1)*(N+1)-1), directionTerm N j) =
        ∑ k ∈ Finset.Ico ((m+1)*(N+1)) ((m+1+1)*(N+1)),
          squareWave N k^2*reciprocalWeight k := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have ha : 0 < (m+1)*(N+1) := by positivity
      have hb : 0 < (m+1+1)*(N+1) := by positivity
      have hlen : (m+1+1)*(N+1)-1-((m+1)*(N+1)-1) =
          (m+1+1)*(N+1)-(m+1)*(N+1) := by omega
      rw [hlen]
      apply Finset.sum_congr rfl
      intro j hj
      unfold directionTerm
      rw [show 1+((m+1)*(N+1)-1+j) = (m+1)*(N+1)+j by omega]
    rw [he, direction_block_exact N (m+1) (by omega)]
    push_cast
    ring

open Filter Topology in
/-- Exact scale invariance of the entire infinite energy of the
correction direction. No truncation or asymptotic error is involved. -/
theorem globalA_scale_exact (N : ℕ) :
    ((N:ℝ)+1)*globalA N = globalA 0 := by
  have hs : Tendsto (fun m : ℕ => (m+1)*(N+1)-1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, fun m hm => ?_⟩
    calc
      b ≤ m := hm
      _ ≤ (m+1)*(N+1)-1 := by
        have hh := Nat.mul_le_mul_left (m+1) (show 1 ≤ N+1 by omega)
        rw [Nat.mul_one] at hh
        omega
  have hN := ((direction_summable N).hasSum.tendsto_sum_nat.comp hs).const_mul ((N:ℝ)+1)
  have h0 := (direction_summable 0).hasSum.tendsto_sum_nat
  have he (m : ℕ) :
      ((N:ℝ)+1)*(∑ j ∈ Finset.range ((m+1)*(N+1)-1), directionTerm N j) =
      ∑ j ∈ Finset.range m, directionTerm 0 j := by
    have hz := direction_prefix_blocks 0 m
    simp only [Nat.zero_add, mul_one, Nat.add_sub_cancel, Nat.cast_zero,
      zero_add, div_one] at hz
    rw [direction_prefix_blocks, hz]
    have hc : (N:ℝ)+1 ≠ 0 := by positivity
    field_simp
  change Tendsto (fun m : ℕ => ((N:ℝ)+1)*(∑ j ∈ Finset.range ((m+1)*(N+1)-1), directionTerm N j)) atTop (𝓝 (((N:ℝ)+1)*globalA N)) at hN
  change Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, directionTerm 0 j) atTop (𝓝 (globalA 0)) at h0
  simp_rw [he] at hN
  exact tendsto_nhds_unique hN h0

theorem globalA_exact_ratio (N : ℕ) :
    globalA N = globalA 0/((N:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (N:ℝ)+1 ≠ 0)).2
  rw [mul_comm, globalA_scale_exact]

/-- The exact native optimal gain has one common scale parameter, not
an arbitrary independent denominator for every N. -/
theorem native_DN_common_scale (N : ℕ) :
    ATK.Conditional.Riemann.DN (2*(N+1)) ≤
    ATK.Conditional.Riemann.residualSq (N+1) (corrected N) -
      (((N:ℝ)+1)*globalB N^2)/globalA 0 := by
  have h := ATK.BDGlobalNativeImprovement.DN_improved_upper N
  rw [globalA_exact_ratio] at h
  convert h using 1
  rw [div_div_eq_mul_div]
  ring

/-- On entire even blocks the global correction cannot change the true
residual at all; those residual components survive every choice of v. -/
theorem two_even_block_unchanged (N q k : ℕ) (v : ℝ) (hq : q%2=0)
    (h0 : q*(N+1) ≤ k) (h1 : k < (q+1)*(N+1)) :
    mobiusIntercept (twoCoeff N v) k = mobiusIntercept (corrected N) k := by
  rw [two_global_direction, squareWave_on_block N q k h0 h1, hq]
  simp

theorem two_even_block_floor (N q : ℕ) (v : ℝ) (hq : q%2=0) (hp : 0<q) :
    (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)), cellWeight N k) ≤ twoEnergy N v := by
  let a := q*(N+1)
  let b := (q+1)*(N+1)
  have ha : 0<a := by dsimp [a]; positivity
  have hb : a≤b := by dsimp [a,b]; nlinarith
  let f : ℕ → ℝ := fun j => mobiusIntercept (twoCoeff N v) (1+j)^2*reciprocalWeight (1+j)
  have h := (two_global_summable N v).sum_le_tsum (Finset.Ico (a-1) (b-1))
    (fun j hj => mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _))
  change (∑ j ∈ Finset.Ico (a-1) (b-1), f j) ≤ twoEnergy N v at h
  have he : (∑ k ∈ Finset.Ico a b, cellWeight N k) =
      ∑ j ∈ Finset.Ico (a-1) (b-1), f j := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    rw [show b-1-(a-1)=b-a by omega]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [show 1+(a-1+j)=a+j by omega]
    rw [two_even_block_unchanged N q (a+j) v hq (by dsimp [a]; omega)
      (by have := Finset.mem_range.mp hj; change a+j<b; omega)]
    unfold cellWeight reciprocalWeight
    ring
  change (∑ k ∈ Finset.Ico a b, cellWeight N k) ≤ twoEnergy N v
  rw [he]
  exact h

#print axioms squareWave_on_block
#print axioms direction_block_exact
#print axioms direction_prefix_blocks
#print axioms globalA_scale_exact
#print axioms globalA_exact_ratio
#print axioms native_DN_common_scale
#print axioms two_even_block_unchanged
#print axioms two_even_block_floor
end ATK.BDMobiusArithmetic
