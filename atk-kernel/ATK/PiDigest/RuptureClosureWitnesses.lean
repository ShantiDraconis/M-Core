import Mathlib

/-!
# Pi digest audit 107 — `RuptureClosureWitnesses` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `9d28e72dec2cece408a0a5db73478b1d05ddffb8`,
path `formal/RuptureClosureWitnesses.lean`, blob `6757a816c8126c340290473b9ca2d966274f40f8`.

Namespace moved to `ATK.PiDigest.RuptureClosure`. Edits:
* deterministic ring step instead of open simp
* avoids ring_nf under abs; abs_add_le checked in pinned Mathlib 56a00585

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.RuptureClosure
abbrev D := ZMod 10
def R (x y : D) := y-x
theorem compensation (x y z : D) : R x y + R y z = 0 ↔ z=x := by
 simp only [R]
 rw [show y-x+(z-y)=z-x by ring]
 exact sub_eq_zero
theorem inverse (x y : D) : R x y + R y x = 0 := by
 show y - x + (x - y) = 0
 ring
def comp (x : D) := 9-x
theorem comp_involution (x : D) : comp (comp x)=x := by
 simp only [comp]
 ring
theorem translation_diff (x y c : D) : (y+c)-(x+c)=y-x := by ring
theorem residual_bound (x y z : ℝ) : |z-x| ≤ |y-x|+|z-y| := by
 have h := abs_add_le (y-x) (z-y)
 rwa [show y - x + (z - y) = z - x by ring] at h
theorem witness_complement : ([0,1,2,3,4,5] : List D).map comp = [9,8,7,6,5,4] := by decide
theorem witness_reconvergence :
 ([9,8,7,6,5,4,8,9,7,0,9,0,3,8,2,6,8,9] : List Nat).drop 11 =
 ([0,1,2,3,4,5,0,3,8,2,6,8,9] : List Nat).drop 6 := by decide
#print axioms compensation
#print axioms inverse
#print axioms comp_involution
#print axioms translation_diff
#print axioms residual_bound
#print axioms witness_complement
#print axioms witness_reconvergence
end ATK.PiDigest.RuptureClosure
