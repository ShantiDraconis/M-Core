import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

namespace ATK.BSDUniversalCoefficientBound

/-- Local bounds imply a global bound for a multiplicative arithmetic function.
    This is a transport lemma, not a proof of the local Euler-factor bounds. -/
theorem global_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      |f (p ^ k)| ≤ (p : ℤ) ^ (2 * k)) (n : ℕ) :
    |f n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn0 : n ≠ 0 := hn.ne'
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hf hn0]
    unfold Finsupp.prod
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ p ∈ n.factorization.support, ((p : ℤ) ^ n.factorization p) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p hp => ?_)
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
        have hk : 1 ≤ n.factorization p := Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp hp)
        rw [← pow_mul, Nat.mul_comm (n.factorization p) 2]
        exact hlocal p hpr (n.factorization p) hk
      _ = (n : ℤ) ^ 2 := by
        rw [Finset.prod_pow]
        have h := Nat.prod_factorization_pow_eq_self hn0
        unfold Finsupp.prod at h
        have h' : (∏ p ∈ n.factorization.support, (p : ℤ) ^ n.factorization p) = (n : ℤ) := by
          exact_mod_cast h
        rw [h']

#print axioms global_bound

end ATK.BSDUniversalCoefficientBound
