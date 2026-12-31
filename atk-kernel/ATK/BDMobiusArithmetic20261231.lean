import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATK.BDMobiusArithmetic
noncomputable def muReal (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

noncomputable def coeff (N : ℕ) : Fin N → ℝ :=
  fun i => -muReal (i.val+1)

theorem divisor_sum (k : ℕ) :
    ∑ d ∈ k.divisors, muReal d = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa [muReal] using h

theorem divisor_incidence (N k : ℕ) (hk : 0 < k) (hN : k ≤ N) :
    (∑ i : Fin N, if i.val+1 ∣ k then muReal (i.val+1) else 0) =
    ∑ d ∈ k.divisors, muReal d := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i.val+1)
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hi).2, hk.ne'⟩
  · intro i hi j hj hij
    exact Fin.ext (by omega)
  · intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hp := Nat.pos_of_dvd_of_pos hdiv hk
    have hle := Nat.le_of_dvd hk hdiv
    refine ⟨⟨d-1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert hdiv using 1 <;> omega
  · intro i hi
    rfl


noncomputable def mobiusIntercept {N : ℕ} (c : Fin N → ℝ) (k : ℕ) : ℝ :=
  1 + ∑ d : Fin N, c d * ((k / (d.val+1) : ℕ) : ℝ)

theorem intercept_jump {N : ℕ} (c : Fin N → ℝ) (k : ℕ) :
    mobiusIntercept c (k+1) - mobiusIntercept c k =
      ∑ d : Fin N, if d.val+1 ∣ k+1 then c d else 0 := by
  unfold mobiusIntercept
  simp_rw [Nat.succ_div (a := k), Nat.cast_add, mul_add]
  rw [Finset.sum_add_distrib]
  have he : (∑ d : Fin N, c d * ↑(if d.val+1 ∣ k+1 then 1 else 0 : ℕ)) =
      ∑ d : Fin N, if d.val+1 ∣ k+1 then c d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [he]
  ring

theorem intercept_zero {N : ℕ} (c : Fin N → ℝ) : mobiusIntercept c 0 = 1 := by
  simp [mobiusIntercept]

theorem coeff_jump (N k : ℕ) (hk : k+1 ≤ N) :
    mobiusIntercept (coeff N) (k+1) - mobiusIntercept (coeff N) k =
    -(if k+1 = 1 then 1 else 0) := by
  rw [intercept_jump, ← divisor_sum]
  unfold coeff
  rw [← divisor_incidence N (k+1) (by omega) hk, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem coeff_prefix (N k : ℕ) (hk : 1 ≤ k) (hN : k ≤ N) :
    mobiusIntercept (coeff N) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hj := coeff_jump N k hN
    by_cases he : k = 0
    · subst k
      simp [intercept_zero] at hj
      linarith
    · have hprev := ih (by omega) (by omega)
      rw [hprev] at hj
      have hneq : k+1 ≠ 1 := by omega
      simp [he] at hj
      exact hj

#print axioms mobiusIntercept
#print axioms intercept_jump
#print axioms coeff_jump
#print axioms coeff_prefix
#print axioms divisor_sum
#print axioms divisor_incidence
end ATK.BDMobiusArithmetic
