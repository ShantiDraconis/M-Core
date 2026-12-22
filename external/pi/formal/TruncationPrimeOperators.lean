import Mathlib
namespace TruncationPrimeOperators
def extend (t : Nat) (d : Fin 10) : Nat := 10*t+d.val
def residue (t m : Nat) : Nat := t % m
def replaceDigit (t j a b : Nat) : Int :=
  (t : Int) + ((b : Int) - (a : Int)) * 10^j
def primeExtension (t : Nat) (d : Fin 10) : Prop := Nat.Prime (extend t d)
theorem extend_mod (t : Nat) (d : Fin 10) (m : Nat) :
    extend t d % m = (10*(t%m)+d.val)%m := by
  simp [extend, Nat.add_mod, Nat.mul_mod]
theorem extend_even (t : Nat) (d : Fin 10) :
    extend t d % 2 = d.val % 2 := by
  unfold extend
  omega
theorem replace_identity (t j a : Nat) : replaceDigit t j a a = t := by
  simp [replaceDigit]
theorem replace_composition (t j a b c : Nat) :
    replaceDigit t j a b + ((c : Int)-(b : Int))*10^j = replaceDigit t j a c := by
  unfold replaceDigit
  ring
#print axioms extend_mod
#print axioms extend_even
#print axioms replace_identity
#print axioms replace_composition
end TruncationPrimeOperators
