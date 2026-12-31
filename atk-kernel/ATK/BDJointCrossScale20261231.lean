import ATK.BDJointCorrectionSchur20261231

namespace ATK.BDMobiusArithmetic

theorem secondWave_on_block (N q k : ℕ) (h0 : q*(N+1)≤k)
    (h1 : k<(q+1)*(N+1)) :
    squareWave (2*(N+1)-1) k = (((q/2)%2:ℕ):ℝ) := by
  unfold squareWave
  rw [show 2*(N+1)-1+1=2*(N+1) by omega, Nat.mul_comm 2 (N+1),
    ← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt_le h0 h1]

theorem mutual_block_exact (N q : ℕ) (hq : 0<q) :
    (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
        squareWave N k*squareWave (2*(N+1)-1) k*reciprocalWeight k) =
      ((q%2:ℕ):ℝ)*(((q/2)%2:ℕ):ℝ)*(1/(q:ℝ)-1/((q:ℝ)+1))/((N:ℝ)+1) := by
  have h := reciprocal_block_weight (q*(N+1)) ((q+1)*(N+1)) (by positivity) (by nlinarith)
  change (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)), reciprocalWeight k) = _ at h
  have ht : (∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
      squareWave N k*squareWave (2*(N+1)-1) k*reciprocalWeight k) =
      ∑ k ∈ Finset.Ico (q*(N+1)) ((q+1)*(N+1)),
        ((q%2:ℕ):ℝ)*(((q/2)%2:ℕ):ℝ)*reciprocalWeight k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [squareWave_on_block N q k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2,
      secondWave_on_block N q k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
  rw [ht,← Finset.mul_sum,h]
  push_cast
  have hq' : (q:ℝ)≠0 := by positivity
  have hq1 : (q:ℝ)+1≠0 := by positivity
  have hN : (N:ℝ)+1≠0 := by positivity
  field_simp

theorem mutual_prefix_blocks (N m : ℕ) :
    (∑ j ∈ Finset.range ((m+1)*(N+1)-1), mutualTerm N j) =
    (∑ q ∈ Finset.range m, (((q+1)%2:ℕ):ℝ)*((((q+1)/2)%2:ℕ):ℝ) *
      (1/((q:ℝ)+1)-1/((q:ℝ)+2)))/((N:ℝ)+1) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add,one_mul,Nat.add_sub_cancel,Finset.range_zero,
      Finset.sum_empty,zero_div]
    apply Finset.sum_eq_zero
    intro j hj
    unfold mutualTerm
    rw [squareWave_early_zero _ _ (by have := Finset.mem_range.mp hj; omega)]
    ring
  | succ m ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (show (m+1)*(N+1)-1 ≤ (m+1+1)*(N+1)-1 from
      Nat.sub_le_sub_right (Nat.mul_le_mul_right (N+1) (by omega)) 1),
      ih,Finset.sum_range_succ,add_div]
    congr 1
    have he : (∑ j ∈ Finset.Ico ((m+1)*(N+1)-1) ((m+1+1)*(N+1)-1), mutualTerm N j) =
        ∑ k ∈ Finset.Ico ((m+1)*(N+1)) ((m+1+1)*(N+1)),
          squareWave N k*squareWave (2*(N+1)-1) k*reciprocalWeight k := by
      rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
      have ha : 0<(m+1)*(N+1) := by positivity
      have hb : 0<(m+1+1)*(N+1) := by positivity
      rw [show (m+1+1)*(N+1)-1-((m+1)*(N+1)-1) =
          (m+1+1)*(N+1)-(m+1)*(N+1) by omega]
      apply Finset.sum_congr rfl
      intro j hj
      unfold mutualTerm
      rw [show 1+((m+1)*(N+1)-1+j) = (m+1)*(N+1)+j by omega]
    rw [he,mutual_block_exact N (m+1) (by omega)]
    push_cast
    ring

open Filter Topology in
theorem mutual_scale_exact (N : ℕ) :
    ((N:ℝ)+1)*mutualA N = mutualA 0 := by
  have hs : Tendsto (fun m : ℕ => (m+1)*(N+1)-1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, fun m hm => ?_⟩
    calc
      b ≤ m := hm
      _ ≤ (m+1)*(N+1)-1 := by
        have hh := Nat.mul_le_mul_left (m+1) (show 1≤N+1 by omega)
        rw [Nat.mul_one] at hh
        omega
  have hN := ((mutual_summable N).hasSum.tendsto_sum_nat.comp hs).const_mul ((N:ℝ)+1)
  have h0 := (mutual_summable 0).hasSum.tendsto_sum_nat
  have he (m : ℕ) :
      ((N:ℝ)+1)*(∑ j ∈ Finset.range ((m+1)*(N+1)-1), mutualTerm N j) =
      ∑ j ∈ Finset.range m, mutualTerm 0 j := by
    have hz := mutual_prefix_blocks 0 m
    simp only [mul_one,Nat.add_sub_cancel,Nat.cast_zero,zero_add,div_one] at hz
    rw [mutual_prefix_blocks,hz]
    have hc : (N:ℝ)+1≠0 := by positivity
    field_simp
  change Tendsto (fun m : ℕ => ((N:ℝ)+1)*(∑ j ∈ Finset.range ((m+1)*(N+1)-1),mutualTerm N j)) atTop
    (𝓝 (((N:ℝ)+1)*mutualA N)) at hN
  change Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, mutualTerm 0 j) atTop
    (𝓝 (mutualA 0)) at h0
  simp_rw [he] at hN
  exact tendsto_nhds_unique hN h0

theorem mutual_scale_ratio (N : ℕ) :
    mutualA N = mutualA 0/((N:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (N:ℝ)+1≠0)).2
  rw [mul_comm,mutual_scale_exact]

#print axioms secondWave_on_block
#print axioms mutual_block_exact
#print axioms mutual_prefix_blocks
#print axioms mutual_scale_exact
#print axioms mutual_scale_ratio
end ATK.BDMobiusArithmetic
