import Mathlib

/-!
# Pi digest audit 107 — `PositionalPatternDynamics` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `a83c68c41dd514e124b358d8bcecfee670863ff5`,
path `formal/PositionalPatternDynamics.lean`, blob `ae97efd3f748fb3778c1c3279965093b14e8b8ef`.

Namespace moved to `ATK.PiDigest.PositionalPatternDynamics`. Edits:
* linear Int goal with Nat casts; omega avoids dependence on cast placement

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.PositionalPatternDynamics
def Digit := Fin 10
theorem count_conservation (d : Fin 10) (a b : List (Fin 10)) :
    (a ++ b).count d = a.count d + b.count d := by simp
theorem length_conservation (a b : List (Fin 10)) :
    (a ++ b).length = a.length + b.length := by simp
def moment (k : Nat) (a : List (Fin 10)) : Nat :=
  (a.map (fun d => d.val ^ k)).sum
theorem moment_append (k : Nat) (a b : List (Fin 10)) :
    moment k (a ++ b) = moment k a + moment k b := by
  simp [moment]
theorem gap_composition (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    c - a = (b - a) + (c - b) := by omega
theorem gap_positive (a b : Nat) (h : a < b) : 0 < b - a := by omega
theorem variant_difference (p a b : Nat) :
    (10*p+b : Int) - (10*p+a : Int) = (b : Int) - a := by omega
#print axioms count_conservation
#print axioms length_conservation
#print axioms moment_append
#print axioms gap_composition
#print axioms gap_positive
#print axioms variant_difference
end ATK.PiDigest.PositionalPatternDynamics
