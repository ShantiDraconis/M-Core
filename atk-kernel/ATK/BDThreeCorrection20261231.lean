import ATK.BDGlobalLogNative20261231

namespace ATK.BDMobiusArithmetic

/-- A second independent correction scale. The new degree of freedom
changes precisely the coefficients at 2(N+1) and 4(N+1), preserving
the previous exact initial segment and zero exterior slope. -/
noncomputable def threeRaw (N : ℕ) (v w : ℝ) (d : ℕ) : ℝ :=
    twoRaw N v d +
      (if d=2*(N+1)-1 then w else 0) +
      (if d=4*(N+1)-1 then -2*w else 0)

noncomputable def threeCoeff (N : ℕ) (v w : ℝ) : Fin (4*(N+1)) → ℝ :=
  fun i => threeRaw N v w i.val

theorem twoRaw_zero_high (N d : ℕ) (v : ℝ) (hd : 2*(N+1)≤d) :
    twoRaw N v d = 0 := by
  unfold twoRaw
  rw [if_neg (by omega : ¬d<N), if_neg (by omega : d≠N),
    if_neg (by omega : d≠2*(N+1)-1)]
  simp

theorem three_linear_sum (N : ℕ) (v w : ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin (4*(N+1)), threeCoeff N v w i * f i.val) =
      (∑ i : Fin (2*(N+1)), twoCoeff N v i * f i.val) +
      w*f (2*(N+1)-1) - 2*w*f (4*(N+1)-1) := by
  unfold threeCoeff
  rw [Fin.sum_univ_eq_sum_range (fun d => threeRaw N v w d*f d) (4*(N+1))]
  simp_rw [threeRaw, add_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hbase : (∑ d ∈ Finset.range (4*(N+1)), twoRaw N v d*f d) =
      (∑ i : Fin (2*(N+1)), twoCoeff N v i*f i.val) := by
    unfold twoCoeff
    rw [Fin.sum_univ_eq_sum_range (fun d => twoRaw N v d*f d) (2*(N+1))]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2*(N+1) ≤ 4*(N+1) by omega)]
    have hz : (∑ d ∈ Finset.Ico (2*(N+1)) (4*(N+1)), twoRaw N v d*f d) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [twoRaw_zero_high N d v (Finset.mem_Ico.mp hd).1, zero_mul]
    rw [hz,add_zero]
  have h1 : (∑ d ∈ Finset.range (4*(N+1)), (if d=2*(N+1)-1 then w else 0)*f d) =
      w*f (2*(N+1)-1) := by
    rw [Finset.sum_eq_single (2*(N+1)-1)]
    · simp
    · intro d hd hne
      simp [hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  have h2 : (∑ d ∈ Finset.range (4*(N+1)), (if d=4*(N+1)-1 then -2*w else 0)*f d) =
      -2*w*f (4*(N+1)-1) := by
    rw [Finset.sum_eq_single (4*(N+1)-1)]
    · simp
    · intro d hd hne
      simp [hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hbase,h1,h2]
  ring

theorem three_harmonic (N : ℕ) (v w : ℝ) : harmonic (threeCoeff N v w) = 0 := by
  unfold harmonic
  simp_rw [div_eq_mul_inv]
  rw [three_linear_sum N v w (fun d => ((d:ℝ)+1)⁻¹)]
  have hf : (∑ i : Fin (2*(N+1)), twoCoeff N v i*((i.val:ℝ)+1)⁻¹) = 0 := by
    simpa only [harmonic, div_eq_mul_inv] using two_harmonic N v
  rw [hf]
  have h2 : (((2*(N+1)-1:ℕ):ℝ)+1) = 2*((N:ℝ)+1) := by
    rw [Nat.cast_sub (by omega : 1≤2*(N+1))]
    push_cast
    ring
  have h4 : (((4*(N+1)-1:ℕ):ℝ)+1) = 4*((N:ℝ)+1) := by
    rw [Nat.cast_sub (by omega : 1≤4*(N+1))]
    push_cast
    ring
  rw [h2,h4]
  have hN : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem three_intercept (N k : ℕ) (v w : ℝ) :
    mobiusIntercept (threeCoeff N v w) k =
      mobiusIntercept (twoCoeff N v) k + w*squareWave (2*(N+1)-1) k := by
  unfold mobiusIntercept
  rw [three_linear_sum N v w (fun d => ((k/(d+1):ℕ):ℝ))]
  rw [show 2*(N+1)-1+1 = 2*(N+1) by omega,
    show 4*(N+1)-1+1 = 4*(N+1) by omega]
  have h := squareWave_floor (2*(N+1)-1) k
  rw [show 2*(N+1)-1+1 = 2*(N+1) by omega,
    show 2*(2*(N+1)) = 4*(N+1) by omega] at h
  rw [← h]
  ring

theorem three_prefix (N k : ℕ) (v w : ℝ) (hk : 1≤k) (hN : k≤N) :
    mobiusIntercept (threeCoeff N v w) k = 0 := by
  rw [three_intercept,two_prefix N k v hk hN,
    squareWave_early_zero _ _ (by omega)]
  ring

/-- The second degree of freedom is genuine: it changes an entire even
block of the first correction, which was invariant under the first v. -/
theorem three_first_even_block (N k : ℕ) (v w : ℝ)
    (hk : 2*(N+1)≤k) (hk' : k<3*(N+1)) :
    mobiusIntercept (threeCoeff N v w) k =
      mobiusIntercept (corrected N) k+w := by
  rw [three_intercept, two_even_block_unchanged N 2 k v (by decide) hk (by omega)]
  have h := squareWave_on_block (2*(N+1)-1) 1 k (by omega) (by omega)
  norm_num at h
  rw [h,mul_one]

#print axioms twoRaw_zero_high
#print axioms three_linear_sum
#print axioms three_harmonic
#print axioms three_intercept
#print axioms three_prefix
#print axioms three_first_even_block
end ATK.BDMobiusArithmetic
