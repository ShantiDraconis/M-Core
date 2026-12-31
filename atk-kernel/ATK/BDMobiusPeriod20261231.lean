import ATK.BDMobiusCorrectedArithmetic20261231
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq

namespace ATK.BDMobiusArithmetic

/-- An exact affine drift law for integer translates by any common multiple
of the denominator support. No assumption on the signs of the coefficients. -/
theorem intercept_translate {N : ℕ} (c : Fin N → ℝ) (L k : ℕ)
    (hL : ∀ i : Fin N, i.val+1 ∣ L) :
    mobiusIntercept c (k+L) = mobiusIntercept c k + (L:ℝ)*harmonic c := by
  unfold mobiusIntercept harmonic
  have hf (i : Fin N) : ((L/(i.val+1):ℕ):ℝ) = (L:ℝ)/((i.val:ℝ)+1) := by
    apply (eq_div_iff (by positivity : ((i.val:ℝ)+1) ≠ 0)).2
    exact_mod_cast Nat.div_mul_cancel (hL i)
  simp_rw [Nat.add_div_of_dvd_left (hL _), Nat.cast_add, mul_add]
  rw [Finset.sum_add_distrib]
  have he : (∑ i : Fin N, c i * ((L/(i.val+1):ℕ):ℝ)) =
      (L:ℝ) * ∑ i : Fin N, c i / ((i.val:ℝ)+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf]
    ring
  rw [he]
  ring

/-- The exact common multiple is the least common multiple of denominators. -/
def denominatorPeriod (N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (N+1))).lcm (fun i => i.val+1)

theorem denominatorPeriod_pos (N : ℕ) : 0 < denominatorPeriod N := by
  apply Nat.pos_of_ne_zero
  unfold denominatorPeriod
  intro h
  obtain ⟨i,hi,hi0⟩ := Finset.lcm_eq_zero_iff.mp h
  omega

theorem denominatorPeriod_dvd (N : ℕ) (i : Fin (N+1)) :
    i.val+1 ∣ denominatorPeriod N := by
  exact Finset.dvd_lcm (f := fun j : Fin (N+1) => j.val+1) (Finset.mem_univ i)

theorem denominatorPeriod_minimal (N L : ℕ)
    (hL : ∀ i : Fin (N+1), i.val+1 ∣ L) :
    denominatorPeriod N ∣ L := by
  apply Finset.lcm_dvd
  intro i hi
  exact hL i

theorem corrected_period (N k : ℕ) :
    mobiusIntercept (corrected N) (k+denominatorPeriod N) =
    mobiusIntercept (corrected N) k := by
  rw [intercept_translate _ _ _ (denominatorPeriod_dvd N), corrected_harmonic]
  ring

theorem corrected_period_multiple (N k q : ℕ) :
    mobiusIntercept (corrected N) (k+q*denominatorPeriod N) =
    mobiusIntercept (corrected N) k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, corrected_period, ih]

theorem corrected_period_mod (N k : ℕ) :
    mobiusIntercept (corrected N) k =
    mobiusIntercept (corrected N) (k % denominatorPeriod N) := by
  conv_lhs => rw [← Nat.mod_add_div k (denominatorPeriod N), Nat.mul_comm]
  exact corrected_period_multiple N _ _

/-- A certified finite-period maximum bound controls every integer cell,
not merely the enumerated prefix. -/
theorem corrected_period_bound (N k : ℕ) (H : ℝ)
    (hH : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    |mobiusIntercept (corrected N) k| ≤ H := by
  rw [corrected_period_mod]
  exact hH _ (Nat.mod_lt _ (denominatorPeriod_pos N))

/-- Exact finite telescoping weight over a block of reciprocal cells. -/
theorem reciprocal_block_weight (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, 1/((k:ℝ)*((k:ℝ)+1)) =
     1/(a:ℝ) - 1/(b:ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      have hb : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
      have hb1 : (b:ℝ)+1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · have he : a = b+1 := by omega
      subst a
      simp

/-- Rigorous period-to-tail control on every finite block. Together with
the positive series limit this yields the rational remainder bound H²/a. -/
theorem corrected_block_tail_bound (N a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (H : ℝ) (hH : 0 ≤ H)
    (hper : ∀ j < denominatorPeriod N, |mobiusIntercept (corrected N) j| ≤ H) :
    (∑ k ∈ Finset.Ico a b, mobiusIntercept (corrected N) k ^ 2 /
         ((k:ℝ)*((k:ℝ)+1))) ≤ H^2 * (1/(a:ℝ) - 1/(b:ℝ)) := by
  rw [← reciprocal_block_weight a b ha hab, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have h1 := corrected_period_bound N k H hper
  have h2 : mobiusIntercept (corrected N) k ^ 2 ≤ H^2 := by
    have h3 := mul_nonneg (sub_nonneg.mpr h1)
      (add_nonneg hH (abs_nonneg (mobiusIntercept (corrected N) k)))
    nlinarith [sq_abs (mobiusIntercept (corrected N) k)]
  have hk1 : 0 < k := by have := Finset.mem_Ico.mp hk; omega
  have hr : 0 ≤ (k:ℝ)*((k:ℝ)+1) := by positivity
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right h2 hr

#print axioms intercept_translate
#print axioms denominatorPeriod_pos
#print axioms denominatorPeriod_dvd
#print axioms denominatorPeriod_minimal
#print axioms corrected_period
#print axioms corrected_period_multiple
#print axioms corrected_period_mod
#print axioms corrected_period_bound
#print axioms reciprocal_block_weight
#print axioms corrected_block_tail_bound
end ATK.BDMobiusArithmetic
