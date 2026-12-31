import ATK.BDFirstBlockVariance20261231

/-! Two independent correction coefficients. The first removes the exact
first omitted-block mean, and a more distant coefficient restores zero
exterior slope without changing that block. The later tail must be retained. -/
namespace ATK.BDMobiusArithmetic

noncomputable def distantValue (N : ℕ) (v : ℝ) : ℝ :=
  2*((N:ℝ)+1)*muHarmonic N - 2*v

noncomputable def twoRaw (N : ℕ) (v : ℝ) (d : ℕ) : ℝ :=
  (if d < N then -muReal (d+1) else 0) +
  (if d = N then v else 0) +
  (if d = 2*(N+1)-1 then distantValue N v else 0)

noncomputable def twoCoeff (N : ℕ) (v : ℝ) : Fin (2*(N+1)) → ℝ :=
  fun i => twoRaw N v i.val

theorem two_linear_sum (N : ℕ) (v : ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin (2*(N+1)), twoCoeff N v i * f i.val) =
      (∑ i : Fin N, coeff N i * f i.val) +
      v*f N + distantValue N v * f (2*(N+1)-1) := by
  unfold twoCoeff
  rw [Fin.sum_univ_eq_sum_range (fun d => twoRaw N v d*f d) (2*(N+1))]
  simp_rw [twoRaw, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hbase : (∑ d ∈ Finset.range (2*(N+1)),
      (if d < N then -muReal (d+1) else 0)*f d) =
      (∑ i : Fin N, coeff N i*f i.val) := by
    unfold coeff
    rw [Fin.sum_univ_eq_sum_range (fun d => -muReal (d+1)*f d) N]
    rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ 2*(N+1) by omega)]
    have hz : (∑ d ∈ Finset.Ico N (2*(N+1)),
       (if d<N then -muReal (d+1) else 0)*f d) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hd).1), zero_mul]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_pos (Finset.mem_range.mp hd)]
  have hfirst : (∑ d ∈ Finset.range (2*(N+1)), (if d=N then v else 0)*f d) =
      v*f N := by
    rw [Finset.sum_eq_single N]
    · simp
    · intro d hd hne
      simp [hne]
    · intro hn
      exfalso
      exact hn (Finset.mem_range.mpr (by omega))
  have hlast : (∑ d ∈ Finset.range (2*(N+1)),
      (if d=2*(N+1)-1 then distantValue N v else 0)*f d) =
      distantValue N v * f (2*(N+1)-1) := by
    rw [Finset.sum_eq_single (2*(N+1)-1)]
    · simp
    · intro d hd hne
      simp [hne]
    · intro hn
      exfalso
      exact hn (Finset.mem_range.mpr (by omega))
  rw [hbase,hfirst,hlast]

theorem two_harmonic (N : ℕ) (v : ℝ) : harmonic (twoCoeff N v) = 0 := by
  unfold harmonic
  simp_rw [div_eq_mul_inv]
  rw [two_linear_sum N v (fun d => ((d:ℝ)+1)⁻¹)]
  have hf : (∑ i : Fin N, coeff N i * ((i.val:ℝ)+1)⁻¹) =
      -muHarmonic N := by
    simpa only [harmonic, div_eq_mul_inv] using coeff_harmonic N
  rw [hf]
  unfold distantValue
  have hcast : (((2*(N+1)-1:ℕ):ℝ)+1) = 2*((N:ℝ)+1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(N+1))]
    push_cast
    ring
  rw [hcast]
  have hn : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem two_intercept (N k : ℕ) (v : ℝ) :
    mobiusIntercept (twoCoeff N v) k = mobiusIntercept (coeff N) k +
      v*((k/(N+1):ℕ):ℝ) + distantValue N v*((k/(2*(N+1)):ℕ):ℝ) := by
  unfold mobiusIntercept
  rw [two_linear_sum N v (fun d => ((k/(d+1):ℕ):ℝ))]
  rw [show 2*(N+1)-1+1 = 2*(N+1) by omega]
  ring

theorem two_prefix (N k : ℕ) (v : ℝ) (hk : 1 ≤ k) (hN : k ≤ N) :
    mobiusIntercept (twoCoeff N v) k = 0 := by
  rw [two_intercept, coeff_prefix N k hk hN,
    Nat.div_eq_of_lt (show k < N+1 by omega),
    Nat.div_eq_of_lt (show k < 2*(N+1) by omega)]
  simp

theorem two_firstBlock (N k : ℕ) (v : ℝ) (hk : N+1 ≤ k)
    (h2 : k < 2*(N+1)) :
    mobiusIntercept (twoCoeff N v) k = v+mertensIncrement N k := by
  have h := corrected_first_block N k hk h2
  rw [corrected_intercept,
      Nat.div_eq_of_lt_le (k := 1) (by omega : 1*(N+1) ≤ k)
        (by omega : k < (1+1)*(N+1))] at h
  simp only [Nat.cast_one,mul_one] at h
  change mobiusIntercept (coeff N) k + _ = _ + mertensIncrement N k at h
  rw [two_intercept,
    Nat.div_eq_of_lt_le (k := 1) (by omega : 1*(N+1) ≤ k)
        (by omega : k < (1+1)*(N+1)),
    Nat.div_eq_of_lt h2]
  simp
  linarith

noncomputable def twoOptimal (N : ℕ) : Fin (2*(N+1)) → ℝ :=
  twoCoeff N (-firstBlockMean N)

theorem two_optimal_firstBlock (N : ℕ) :
    (∑ k ∈ firstBlock N, mobiusIntercept (twoOptimal N) k ^ 2 /
       ((k:ℝ)*((k:ℝ)+1))) = firstBlockVariance N := by
  have he : (∑ k ∈ firstBlock N, mobiusIntercept (twoOptimal N) k ^ 2 /
        ((k:ℝ)*((k:ℝ)+1))) = firstBlockObjective N (-firstBlockMean N) := by
    unfold twoOptimal firstBlockObjective reciprocalWeight
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_Ico.mp hk
    rw [two_firstBlock N k _ h.1 h.2]
    ring
  rw [he, firstBlockObjective_minimizer]

theorem two_optimal_firstBlock_improvement (N : ℕ) :
    (∑ k ∈ firstBlock N, mobiusIntercept (corrected N) k ^ 2 /
        ((k:ℝ)*((k:ℝ)+1))) -
    (∑ k ∈ firstBlock N, mobiusIntercept (twoOptimal N) k ^ 2 /
       ((k:ℝ)*((k:ℝ)+1))) =
    (((N:ℝ)+1)*muHarmonic N+firstBlockMean N)^2/(2*((N:ℝ)+1)) := by
  rw [corrected_firstBlock_energy, two_optimal_firstBlock]
  ring

#print axioms two_linear_sum
#print axioms two_harmonic
#print axioms two_intercept
#print axioms two_prefix
#print axioms two_firstBlock
#print axioms two_optimal_firstBlock
#print axioms two_optimal_firstBlock_improvement
end ATK.BDMobiusArithmetic
