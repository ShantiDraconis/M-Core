import ATK.BDJointCrossConstant20261231

namespace ATK.BDMobiusArithmetic

/-- In the first omitted native reciprocal block the second direction
vanishes. The first correction shifts all cells by the same scalar. -/
theorem three_first_block_exact (N k : ℕ) (v w : ℝ)
    (hk : N+1≤k) (hk' : k<2*(N+1)) :
    mobiusIntercept (threeCoeff N v w) k = v+mertensIncrement N k := by
  rw [three_intercept,squareWave_early_zero _ _ (by omega), mul_zero, add_zero,
    two_firstBlock N k v hk hk']

theorem mertensIncrement_step (N k : ℕ) (hk : N≤k) :
    mertensIncrement N (k+1)-mertensIncrement N k = muReal (k+1) := by
  unfold mertensIncrement
  rw [Finset.sum_Ico_succ_top hk]
  ring

/-- Every interior jump of the first omitted block is a genuine Möbius
coefficient. Neither free parameter can affect any of these jumps. -/
theorem three_first_block_jump (N k : ℕ) (v w : ℝ)
    (hk : N+1≤k) (hk' : k+1<2*(N+1)) :
    mobiusIntercept (threeCoeff N v w) (k+1) -
      mobiusIntercept (threeCoeff N v w) k = muReal (k+1) := by
  rw [three_first_block_exact N (k+1) v w (by omega) hk',
    three_first_block_exact N k v w hk (by omega)]
  have h := mertensIncrement_step N k (by omega)
  linarith

noncomputable def firstBlockJumpMass (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (N+1) (2*(N+1)-1), muReal (k+1)^2

theorem firstBlockJumpMass_nonneg (N : ℕ) : 0≤firstBlockJumpMass N := by
  unfold firstBlockJumpMass
  positivity

/-- Summing each genuine adjacent jump bounds the complete unweighted
block energy. Every cell participates at most twice. -/
theorem three_jump_mass_le_unweighted (N : ℕ) (v w : ℝ) :
    firstBlockJumpMass N ≤
      4*(∑ k ∈ firstBlock N, mobiusIntercept (threeCoeff N v w) k^2) := by
  let a := N+1
  let b := 2*(N+1)
  let f : ℕ → ℝ := fun k => mobiusIntercept (threeCoeff N v w) k^2
  have hf (k : ℕ) : 0≤f k := sq_nonneg _
  have hab : a≤b-1 := by dsimp [a,b]; omega
  have hp (k : ℕ) (hk : k ∈ Finset.Ico a (b-1)) : muReal (k+1)^2≤2*f k+2*f (k+1) := by
    have h := Finset.mem_Ico.mp hk
    have he := three_first_block_jump N k v w (by exact h.1) (by change k+1<b; omega)
    rw [← he]
    unfold f
    nlinarith [sq_nonneg (mobiusIntercept (threeCoeff N v w) (k+1)+
      mobiusIntercept (threeCoeff N v w) k)]
  have hs := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  have hleft : (∑ k ∈ Finset.Ico a (b-1), f k) ≤ ∑ k ∈ Finset.Ico a b, f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hh := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨hh.1,by omega⟩
    · intro k hk hnot
      exact hf k
  have hshift : (∑ k ∈ Finset.Ico a (b-1), f (k+1)) =
      ∑ k ∈ Finset.Ico (a+1) b, f k := by
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
    have he : b-1-a=b-(a+1) := by omega
    rw [he]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show a+j+1=a+1+j by omega]
  have hright : (∑ k ∈ Finset.Ico a (b-1), f (k+1)) ≤ ∑ k ∈ Finset.Ico a b, f k := by
    rw [hshift]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hh := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨by omega,hh.2⟩
    · intro k hk hnot
      exact hf k
  change firstBlockJumpMass N ≤ 4*(∑ k ∈ Finset.Ico a b, f k)
  change firstBlockJumpMass N ≤ _ at hs
  linarith

/-- Uniform coefficient-independent weighted floor in the genuine first
omitted block, including every Möbius jump. -/
theorem three_jump_mass_le_weighted (N : ℕ) (v w : ℝ) :
    firstBlockJumpMass N ≤
      16*((N:ℝ)+1)^2 *
        (∑ k ∈ firstBlock N, mobiusIntercept (threeCoeff N v w) k^2*reciprocalWeight k) := by
  let f : ℕ → ℝ := fun k => mobiusIntercept (threeCoeff N v w) k^2
  have hpoint (k : ℕ) (hk : k ∈ firstBlock N) :
      f k ≤ (4*((N:ℝ)+1)^2)*(f k*reciprocalWeight k) := by
    have hh := Finset.mem_Ico.mp hk
    have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hk1 : (k:ℝ)+1 ≤ 2*((N:ℝ)+1) := by
      exact_mod_cast (show k+1≤2*(N+1) by omega)
    have hk2 : (k:ℝ) ≤ 2*((N:ℝ)+1) := by linarith
    have hm := mul_le_mul hk2 hk1 (by positivity : 0≤(k:ℝ)+1) (by positivity : 0≤2*((N:ℝ)+1))
    have hden : 0<(k:ℝ)*((k:ℝ)+1) := by positivity
    have hratio : 1 ≤ (4*((N:ℝ)+1)^2)/((k:ℝ)*((k:ℝ)+1)) :=
      (le_div_iff₀ hden).2 (by nlinarith)
    have hf := mul_le_mul_of_nonneg_left hratio (sq_nonneg (mobiusIntercept (threeCoeff N v w) k))
    unfold f reciprocalWeight
    convert hf using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hs
  have h := three_jump_mass_le_unweighted N v w
  have h4 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤4)
  change (4*(∑ k ∈ firstBlock N, mobiusIntercept (threeCoeff N v w) k^2)) ≤ _ at h4
  calc
    _ ≤ _ := h
    _ ≤ _ := by convert h4 using 1 <;> ring

theorem three_first_block_le_full (N : ℕ) (v w : ℝ) :
    (∑ k ∈ firstBlock N, mobiusIntercept (threeCoeff N v w) k^2*reciprocalWeight k) ≤
      threeEnergy N v w := by
  let a := N+1
  let b := 2*(N+1)
  let f : ℕ → ℝ := fun j => mobiusIntercept (threeCoeff N v w) (1+j)^2*reciprocalWeight (1+j)
  have ha : 0<a := by dsimp [a]; omega
  have hb : a≤b := by dsimp [a,b]; omega
  have hs := (three_energy_summable N v w).sum_le_tsum (Finset.Ico (a-1) (b-1))
    (fun j hj => mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _))
  change (∑ j ∈ Finset.Ico (a-1) (b-1), f j) ≤ threeEnergy N v w at hs
  have he : (∑ k ∈ Finset.Ico a b, mobiusIntercept (threeCoeff N v w) k^2*reciprocalWeight k) =
      ∑ j ∈ Finset.Ico (a-1) (b-1), f j := by
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show b-1-(a-1)=b-a by omega]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [show 1+(a-1+j)=a+j by omega]
  change (∑ k ∈ Finset.Ico a b, mobiusIntercept (threeCoeff N v w) k^2*reciprocalWeight k) ≤ _
  rw [he]
  exact hs

open ATK.Conditional.Riemann

/-- Unconditional obstruction for every pair of coefficients in the
native two-direction family. It is a lower bound on the actual full
L² residual, not on the unrestricted DN infimum. -/
theorem native_jump_mass_floor (N : ℕ) (v w : ℝ) :
    firstBlockJumpMass N/(16*((N:ℝ)+1)^2) ≤
      residualSq (4*(N+1)) (threeCoeff N v w) := by
  rw [native_three_eq]
  have h := three_jump_mass_le_weighted N v w
  have hd : 0<16*((N:ℝ)+1)^2 := by positivity
  apply (div_le_iff₀ hd).2
  exact h.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (three_first_block_le_full N v w) hd.le)

#print axioms three_first_block_exact
#print axioms mertensIncrement_step
#print axioms three_first_block_jump
#print axioms firstBlockJumpMass_nonneg
#print axioms three_jump_mass_le_unweighted
#print axioms three_jump_mass_le_weighted
#print axioms three_first_block_le_full
#print axioms native_jump_mass_floor
end ATK.BDMobiusArithmetic
