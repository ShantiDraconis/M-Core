import ATK.BDMobiusPeriod20261231
import Mathlib.Algebra.BigOperators.Intervals

/-! Complementary reciprocal-cell states retain exact arithmetic. A complete
period has a nonzero mean unless the sum of the (corrected) coefficients takes
a specific independently determined value. This is a necessary restriction on
any vanishing uniform sup/mean-square estimate. -/
namespace ATK.BDMobiusArithmetic

noncomputable def coefficientMass {N : ℕ} (c : Fin N → ℝ) : ℝ := ∑ i, c i

theorem floor_complement (L k d : ℕ) (hL : d ∣ L) (hk : k < L) :
    k/d + (L-1-k)/d + 1 = L/d := by
  have hs : k+(L-1-k)+1 = L := by omega
  have hj := Nat.add_div_of_dvd_add_add_one
    (a := k) (b := L-1-k) (c := d) (by rw [hs]; exact hL)
  have ha : k+(L-1-k) = L-1 := by omega
  rw [ha] at hj
  have hd := Nat.succ_div_of_dvd (a := L-1) (b := d)
    (by rwa [show L-1+1 = L by omega])
  rw [show L-1+1 = L by omega] at hd
  omega

/-- Complement reflection is exact. In particular, zero slope does not
force the average intercept to vanish. -/
theorem intercept_complement {N : ℕ} (c : Fin N → ℝ) (L k : ℕ)
    (hL : ∀ i : Fin N, i.val+1 ∣ L) (hk : k < L) :
    mobiusIntercept c k + mobiusIntercept c (L-1-k) =
       2 + (L:ℝ)*harmonic c - coefficientMass c := by
  have hdiv (i : Fin N) :
      ((k/(i.val+1):ℕ):ℝ)+(((L-1-k)/(i.val+1):ℕ):ℝ) =
        (L:ℝ)/((i.val:ℝ)+1)-1 := by
    have h := floor_complement L k (i.val+1) (hL i) hk
    have hr : ((k/(i.val+1):ℕ):ℝ)+(((L-1-k)/(i.val+1):ℕ):ℝ)+1 =
        ((L/(i.val+1):ℕ):ℝ) := by exact_mod_cast h
    have hf : ((L/(i.val+1):ℕ):ℝ) = (L:ℝ)/((i.val:ℝ)+1) := by
      apply (eq_div_iff (by positivity : ((i.val:ℝ)+1) ≠ 0)).2
      exact_mod_cast Nat.div_mul_cancel (hL i)
    rw [hf] at hr
    linarith
  unfold mobiusIntercept coefficientMass harmonic
  have hs : (∑ i : Fin N, c i * ((k/(i.val+1):ℕ):ℝ)) +
      (∑ i : Fin N, c i * (((L-1-k)/(i.val+1):ℕ):ℝ)) =
      (L:ℝ)*(∑ i : Fin N, c i/((i.val:ℝ)+1)) - ∑ i : Fin N, c i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_add, hdiv]
    ring
  linarith

noncomputable def muSum (N : ℕ) : ℝ := ∑ i : Fin N, muReal (i.val+1)

theorem corrected_mass (N : ℕ) :
    coefficientMass (corrected N) = ((N:ℝ)+1)*muHarmonic N - muSum N := by
  unfold coefficientMass muSum
  rw [Fin.sum_univ_castSucc]
  simp [corrected, coeff, Finset.sum_neg_distrib]
  ring

noncomputable def complementBias (N : ℕ) : ℝ :=
    2 + muSum N - ((N:ℝ)+1)*muHarmonic N

theorem corrected_complement (N k : ℕ) (hk : k < denominatorPeriod N) :
    mobiusIntercept (corrected N) k +
    mobiusIntercept (corrected N) (denominatorPeriod N-1-k) =
    complementBias N := by
  rw [intercept_complement _ _ _ (denominatorPeriod_dvd N) hk,
      corrected_harmonic, corrected_mass]
  unfold complementBias
  ring

/-- Actual reflected end of period, including nonvanishing bias. -/
theorem corrected_period_last (N : ℕ) :
    mobiusIntercept (corrected N) (denominatorPeriod N-1) =
      complementBias N - 1 := by
  have h := corrected_complement N 0 (denominatorPeriod_pos N)
  rw [intercept_zero, Nat.sub_zero] at h
  linarith

theorem corrected_period_mean_exact (N : ℕ) :
    (∑ k ∈ Finset.range (denominatorPeriod N), mobiusIntercept (corrected N) k) =
      (denominatorPeriod N:ℝ)*complementBias N/2 := by
  let L := denominatorPeriod N
  let f : ℕ → ℝ := mobiusIntercept (corrected N)
  have h : (∑ k ∈ Finset.range L, (f k + f (L-1-k))) =
      (L:ℝ)*complementBias N := by
    calc
      _ = ∑ _ ∈ Finset.range L, complementBias N := by
        apply Finset.sum_congr rfl
        intro k hk
        exact corrected_complement N k (Finset.mem_range.mp hk)
      _ = _ := by simp [nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect f L] at h
  change (∑ k ∈ Finset.range L, f k) = _
  linarith

/-- A necessary quantitative constraint for every full-period sup estimate. -/
theorem corrected_period_bias_sup_floor (N : ℕ) (H : ℝ)
    (hH : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    |complementBias N-1| ≤ H :=
  (congrArg abs (corrected_period_last N)) ▸
    hH _ (by have := denominatorPeriod_pos N; omega)

/-- Pair reflection yields a lower bound for the full-period mean square.
It includes all residual signs without cancellation. -/
theorem corrected_period_bias_energy_floor (N : ℕ) :
    (denominatorPeriod N:ℝ)*complementBias N^2/4 ≤
      ∑ k ∈ Finset.range (denominatorPeriod N), mobiusIntercept (corrected N) k ^ 2 := by
  let L := denominatorPeriod N
  let f : ℕ → ℝ := mobiusIntercept (corrected N)
  have hpoint (k : ℕ) (hk : k ∈ Finset.range L) :
      complementBias N^2/2 ≤ f k^2+f (L-1-k)^2 := by
    have he : f k+f (L-1-k) = complementBias N :=
      corrected_complement N k (Finset.mem_range.mp hk)
    rw [← he]
    nlinarith [sq_nonneg (f k-f (L-1-k))]
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun k => f k^2) L] at hs
  simp [nsmul_eq_mul] at hs
  change ((L:ℝ)*complementBias N^2/4) ≤ ∑ k ∈ Finset.range L, f k^2
  linarith

#print axioms floor_complement
#print axioms intercept_complement
#print axioms corrected_mass
#print axioms corrected_complement
#print axioms corrected_period_last
#print axioms corrected_period_mean_exact
#print axioms corrected_period_bias_sup_floor
#print axioms corrected_period_bias_energy_floor
end ATK.BDMobiusArithmetic
