import Mathlib

/-!
# Pi digest audit 107 — `TruncationPrimeOperators` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `cc6b2364dc9f2d563849af8337c300f12f943ae2`,
path `formal/TruncationPrimeOperators.lean`, blob `174ac9be1028835e9a0d7e5e38279436e11556db`.

Namespace moved to `ATK.PiDigest.TruncationPrimeOperators`. Edits:
* Nat.ModEq term proof; simp with Nat.add_mod can loop

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.TruncationPrimeOperators
def extend (t : Nat) (d : Fin 10) : Nat := 10*t+d.val
def residue (t m : Nat) : Nat := t % m
def replaceDigit (t j a b : Nat) : Int :=
  (t : Int) + ((b : Int) - (a : Int)) * 10^j
def primeExtension (t : Nat) (d : Fin 10) : Prop := Nat.Prime (extend t d)
theorem extend_mod (t : Nat) (d : Fin 10) (m : Nat) :
    extend t d % m = (10*(t%m)+d.val)%m :=
  ((Nat.mod_modEq t m).symm.mul_left 10).add_right d.val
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
end ATK.PiDigest.TruncationPrimeOperators
