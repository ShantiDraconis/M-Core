import ATK.BDMobiusPeriod20261231

/-! The first omitted arithmetic block is not merely bounded pointwise:
its exact weighted variance is the irreducible part under any scalar
constant correction. This identifies a concrete obstruction and a
constructive choice of the optimal correction parameter. -/
namespace ATK.BDMobiusArithmetic

noncomputable def firstBlock (N : ℕ) : Finset ℕ := Finset.Ico (N+1) (2*(N+1))
noncomputable def reciprocalWeight (k : ℕ) : ℝ := 1/((k:ℝ)*((k:ℝ)+1))
noncomputable def mertensIncrement (N k : ℕ) : ℝ := ∑ d ∈ Finset.Ico N k, muReal (d+1)
noncomputable def firstBlockMass (N : ℕ) : ℝ := ∑ k ∈ firstBlock N, reciprocalWeight k
noncomputable def firstBlockMoment (N : ℕ) : ℝ :=
  ∑ k ∈ firstBlock N, reciprocalWeight k * mertensIncrement N k
noncomputable def firstBlockMean (N : ℕ) : ℝ := firstBlockMoment N / firstBlockMass N
noncomputable def firstBlockVariance (N : ℕ) : ℝ :=
  ∑ k ∈ firstBlock N, reciprocalWeight k * (mertensIncrement N k-firstBlockMean N)^2
noncomputable def firstBlockObjective (N : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ firstBlock N, reciprocalWeight k * (v+mertensIncrement N k)^2

theorem firstBlockMass_exact (N : ℕ) :
    firstBlockMass N = 1/(2*((N:ℝ)+1)) := by
  unfold firstBlockMass firstBlock reciprocalWeight
  rw [reciprocal_block_weight (N+1) (2*(N+1)) (by omega) (by omega)]
  push_cast
  have h : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem firstBlockMass_pos (N : ℕ) : 0 < firstBlockMass N := by
  rw [firstBlockMass_exact]
  positivity

theorem firstBlock_centered_zero (N : ℕ) :
    (∑ k ∈ firstBlock N, reciprocalWeight k *
      (mertensIncrement N k-firstBlockMean N)) = 0 := by
  unfold firstBlockMean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change firstBlockMoment N - firstBlockMass N *
      (firstBlockMoment N / firstBlockMass N) = 0
  have h := (firstBlockMass_pos N).ne'
  field_simp
  ring

/-- Orthogonal decomposition into centered variance and squared scalar bias. -/
theorem firstBlockObjective_exact (N : ℕ) (v : ℝ) :
    firstBlockObjective N v = firstBlockVariance N +
      firstBlockMass N * (v+firstBlockMean N)^2 := by
  have he (k : ℕ) : reciprocalWeight k * (v+mertensIncrement N k)^2 =
      reciprocalWeight k*(mertensIncrement N k-firstBlockMean N)^2 +
      (2*(v+firstBlockMean N)) *
        (reciprocalWeight k*(mertensIncrement N k-firstBlockMean N)) +
      reciprocalWeight k*(v+firstBlockMean N)^2 := by ring
  unfold firstBlockObjective firstBlockVariance
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      firstBlock_centered_zero, mul_zero, add_zero, ← Finset.sum_mul]
  rfl

theorem firstBlockVariance_nonneg (N : ℕ) : 0 ≤ firstBlockVariance N := by
  unfold firstBlockVariance reciprocalWeight
  exact Finset.sum_nonneg fun k hk => by positivity

theorem firstBlockObjective_min (N : ℕ) (v : ℝ) :
    firstBlockVariance N ≤ firstBlockObjective N v := by
  rw [firstBlockObjective_exact]
  exact le_add_of_nonneg_right (mul_nonneg (firstBlockMass_pos N).le (sq_nonneg _))

theorem firstBlockObjective_minimizer (N : ℕ) :
    firstBlockObjective N (-firstBlockMean N) = firstBlockVariance N := by
  rw [firstBlockObjective_exact]
  simp

theorem firstBlockObjective_minimizer_unique (N : ℕ) (v : ℝ)
    (h : firstBlockObjective N v = firstBlockVariance N) :
    v = -firstBlockMean N := by
  rw [firstBlockObjective_exact] at h
  have hz : firstBlockMass N * (v+firstBlockMean N)^2 = 0 := by linarith
  have hsq := (mul_eq_zero.mp hz).resolve_left (firstBlockMass_pos N).ne'
  nlinarith

theorem corrected_firstBlock_energy (N : ℕ) :
    (∑ k ∈ firstBlock N, mobiusIntercept (corrected N) k ^ 2 /
         ((k:ℝ)*((k:ℝ)+1))) =
    firstBlockVariance N +
      (((N:ℝ)+1)*muHarmonic N+firstBlockMean N)^2/(2*((N:ℝ)+1)) := by
  have he : (∑ k ∈ firstBlock N, mobiusIntercept (corrected N) k ^ 2 /
         ((k:ℝ)*((k:ℝ)+1))) =
      firstBlockObjective N (((N:ℝ)+1)*muHarmonic N) := by
    unfold firstBlockObjective reciprocalWeight mertensIncrement
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_Ico.mp hk
    rw [corrected_first_block N k h.1 h.2]
    ring
  rw [he, firstBlockObjective_exact, firstBlockMass_exact]
  ring

#print axioms firstBlockMass_exact
#print axioms firstBlockMass_pos
#print axioms firstBlock_centered_zero
#print axioms firstBlockObjective_exact
#print axioms firstBlockVariance_nonneg
#print axioms firstBlockObjective_min
#print axioms firstBlockObjective_minimizer
#print axioms firstBlockObjective_minimizer_unique
#print axioms corrected_firstBlock_energy
end ATK.BDMobiusArithmetic
