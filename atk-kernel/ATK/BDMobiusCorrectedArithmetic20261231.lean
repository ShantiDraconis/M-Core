import ATK.BDMobiusArithmetic20261231
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

namespace ATK.BDMobiusArithmetic
noncomputable def muHarmonic (N : ℕ) : ℝ :=
    ∑ i : Fin N, muReal (i.val+1) / ((i.val:ℝ)+1)

noncomputable def corrected (N : ℕ) : Fin (N+1) → ℝ :=
    Fin.lastCases (((N:ℝ)+1)*muHarmonic N) (coeff N)

noncomputable def harmonic {N : ℕ} (c : Fin N → ℝ) : ℝ :=
    ∑ i : Fin N, c i / ((i.val:ℝ)+1)

theorem coeff_harmonic (N : ℕ) : harmonic (coeff N) = -muHarmonic N := by
  unfold harmonic coeff muHarmonic
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem corrected_harmonic (N : ℕ) : harmonic (corrected N) = 0 := by
  unfold harmonic
  rw [Fin.sum_univ_castSucc]
  simp [corrected]
  change harmonic (coeff N) + _ = _
  rw [coeff_harmonic]
  have h : ((N:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem corrected_intercept (N k : ℕ) :
    mobiusIntercept (corrected N) k = mobiusIntercept (coeff N) k +
    ((N:ℝ)+1)*muHarmonic N * ((k/(N+1):ℕ):ℝ) := by
  unfold mobiusIntercept
  rw [Fin.sum_univ_castSucc]
  simp [corrected]
  ring

theorem corrected_prefix (N k : ℕ) (hk : 1 ≤ k) (hN : k ≤ N) :
    mobiusIntercept (corrected N) k = 0 := by
  rw [corrected_intercept, coeff_prefix N k hk hN,
    Nat.div_eq_of_lt (show k < N+1 by omega)]
  simp

theorem corrected_first_block (N k : ℕ) (hk : N+1 ≤ k)
    (h2 : k < 2*(N+1)) :
    mobiusIntercept (corrected N) k =
      ((N:ℝ)+1)*muHarmonic N + ∑ d ∈ Finset.Ico N k, muReal (d+1) := by
  have he := coeff_prefix k k (by omega) le_rfl
  unfold mobiusIntercept coeff at he
  rw [Fin.sum_univ_eq_sum_range (fun d => -muReal (d+1) * ((k/(d+1):ℕ):ℝ)) k] at he
  rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ k by omega)] at he
  have htail : (∑ d ∈ Finset.Ico N k, -muReal (d+1)*((k/(d+1):ℕ):ℝ)) =
      -(∑ d ∈ Finset.Ico N k, muReal (d+1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have h := Finset.mem_Ico.mp hd
    rw [Nat.div_eq_of_lt_le (k := 1) (by omega : 1*(d+1) ≤ k) (by omega : k < (1+1)*(d+1))]
    simp
  rw [htail] at he
  rw [corrected_intercept, Nat.div_eq_of_lt_le (k := 1) (by omega : 1*(N+1) ≤ k) (by omega : k < (1+1)*(N+1))]
  unfold mobiusIntercept coeff
  rw [Fin.sum_univ_eq_sum_range (fun d => -muReal (d+1) * ((k/(d+1):ℕ):ℝ)) N]
  push_cast
  linarith

#print axioms coeff_harmonic
#print axioms corrected_harmonic
#print axioms corrected_intercept
#print axioms corrected_prefix
#print axioms corrected_first_block
end ATK.BDMobiusArithmetic
