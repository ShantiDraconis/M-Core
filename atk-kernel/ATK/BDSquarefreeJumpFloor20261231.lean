import ATK.BDFirstBlockJumpFloor20261231
import Mathlib.NumberTheory.Bertrand

namespace ATK.BDMobiusArithmetic

theorem muReal_sq_indicator (n : ℕ) :
    muReal n^2 = if Squarefree n then 1 else 0 := by
  classical
  unfold muReal
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> simp

/-- The arithmetic mass is exactly the count of squarefree indices,
with no cancellation between Möbius signs. -/
theorem firstBlockJumpMass_count (N : ℕ) :
    firstBlockJumpMass N =
      (((Finset.Ico (N+1) (2*(N+1)-1)).filter
        (fun k => Squarefree (k+1))).card:ℝ) := by
  classical
  unfold firstBlockJumpMass
  simp_rw [muReal_sq_indicator]
  rw [← Finset.sum_filter]
  simp

theorem firstBlockJumpMass_pos_of_N (N : ℕ) (hN : 1≤N) :
    1≤firstBlockJumpMass N := by
  obtain ⟨p,hp,hp0,hp1⟩ := Nat.exists_prime_lt_and_le_two_mul (N+1) (by omega)
  have hp2 : p<2*(N+1) := by
    by_contra! hc
    have he : p=2*(N+1) := by omega
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hp_mem : p-1 ∈ Finset.Ico (N+1) (2*(N+1)-1) :=
    Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have h := Finset.single_le_sum
    (f := fun k => muReal (k+1)^2)
    (fun k hk => sq_nonneg _) hp_mem
  rw [show p-1+1=p by omega,muReal, ArithmeticFunction.moebius_apply_prime hp] at h
  norm_num at h
  exact h

/-- Strict positive floor for every trial vector at each nontrivial
stage. This does not assert a floor independent of N. -/
theorem native_bertrand_jump_floor (N : ℕ) (hN : 1≤N) (v w : ℝ) :
    1/(16*((N:ℝ)+1)^2) ≤
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N v w) := by
  exact (div_le_div_of_nonneg_right (firstBlockJumpMass_pos_of_N N hN)
    (by positivity)).trans (native_jump_mass_floor N v w)

#print axioms muReal_sq_indicator
#print axioms firstBlockJumpMass_count
#print axioms firstBlockJumpMass_pos_of_N
#print axioms native_bertrand_jump_floor
end ATK.BDMobiusArithmetic
