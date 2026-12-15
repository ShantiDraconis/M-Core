import Mathlib

/-!
# Pi digest audit 107 — `UniversalInvariantWitnesses` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `2e021f40e0eb540778223830e417cdf579f11fce`,
path `formal/UniversalInvariantWitnesses.lean`, blob `525264498ab05f415047845fcbd5fff07c723aea`.

Namespace moved to `ATK.PiDigest.UniversalInvariantWitnesses`. Edits:
* none (namespace only)

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.UniversalInvariantWitnesses
abbrev D := ZMod 10
def residual (a b c : D) := b-a-c
theorem W01 : ((2:D)-0, (7:D)-2) = (3-1,8-3) := by decide
theorem W02 : (7:D)-2*2+0 = 8-2*3+1 := by decide
theorem W03 : (residual 0 1 1, residual 2 3 1, residual 7 8 1) = (0,0,0) := by decide
theorem W04 : residual 0 2 1 = 1 := by decide
theorem W05 : (149622:Nat)-149522 = 100 := by decide
theorem invariant_difference (a b c : D) : (b+c)-(a+c)=b-a := by ring
theorem residual_composition (a b d c e : D) :
  residual a d (c+e) = residual a b c + residual b d e := by
  unfold residual
  ring
theorem residual_reversal (a b c : D) :
  residual b a (-c) = -residual a b c := by
  unfold residual
  ring
#print axioms W01
#print axioms W02
#print axioms W03
#print axioms W04
#print axioms W05
#print axioms invariant_difference
#print axioms residual_composition
#print axioms residual_reversal
end ATK.PiDigest.UniversalInvariantWitnesses
