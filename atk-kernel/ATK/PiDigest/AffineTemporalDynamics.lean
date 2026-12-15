import Mathlib

/-!
# Pi digest audit 107 — `AffineTemporalDynamics` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `7839237e89d7ba664003620e8349906301d9b1ad`,
path `formal/AffineTemporalDynamics.lean`, blob `96cea4cdf629bd24d36aa13aa2210ff1cbcd9561`.

Namespace moved to `ATK.PiDigest.AffineTemporalDynamics`. Edits:
* none (namespace only)

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.AffineTemporalDynamics
abbrev D := ZMod 10
def affine (a b x : D) := a*x+b
theorem affine_comp (a b c d x : D) :
  affine a b (affine c d x) = affine (a*c) (a*d+b) x := by
  unfold affine
  ring
theorem reflection_involution (b x : D) :
  affine (-1) b (affine (-1) b x) = x := by
  unfold affine
  ring
theorem diff_covariance (a b x y : D) :
  affine a b y - affine a b x = a*(y-x) := by
  unfold affine
  ring
theorem witnessA :
  ([1,0,5,9,8,8,5] : List D).map (affine 7 1) = [8,1,6,4,7,7,6] := by decide
theorem witnessB :
  ([2,8,0,8,3,2,7] : List D).map (affine 9 5) = [3,7,5,7,2,3,8] := by decide
theorem witnessC :
  (([8,2,8,5,9,0,3] : List D).reverse.map (affine 3 6)) = [5,6,3,1,0,2,0] := by decide
#print axioms affine_comp
#print axioms reflection_involution
#print axioms diff_covariance
#print axioms witnessA
#print axioms witnessB
#print axioms witnessC
end ATK.PiDigest.AffineTemporalDynamics
