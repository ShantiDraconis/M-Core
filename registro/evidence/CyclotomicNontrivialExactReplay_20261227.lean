import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.AdjoinRoot
open Polynomial
noncomputable section
variable (p : ℕ)
def CyclotomicIntegers : Type := AdjoinRoot (cyclotomic p ℤ)

instance : CommRing (CyclotomicIntegers p) := by
  delta CyclotomicIntegers
  infer_instance


namespace CyclotomicIntegers
lemma nontrivial {p} (hp : p ≠ 0) : Nontrivial (CyclotomicIntegers p) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  simp only [ne_eq, Ideal.span_singleton_eq_top]
  intro h
  have hdegree := natDegree_eq_zero_of_isUnit h
  rw [natDegree_cyclotomic] at hdegree
  exact hdegree.not_gt (Nat.totient_pos.2 <| Nat.zero_lt_of_ne_zero hp)


theorem nontrivial_of_prime (p : ℕ) [hp : Fact p.Prime] : Nontrivial (CyclotomicIntegers p) :=
  nontrivial hp.out.ne_zero
end CyclotomicIntegers
#print axioms CyclotomicIntegers.nontrivial
#print axioms CyclotomicIntegers.nontrivial_of_prime

