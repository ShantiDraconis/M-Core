import Mathlib

/-!
# Pi digest audit 107 — `DiscreteRepresentationRecovery` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `2d7bb51e3acf21ef621e3b57e8693bafd4a22a92`,
path `formal/DiscreteRepresentationRecovery.lean`, blob `cd13857c5c9139a616d8bacc813317b6e409328b`.

Namespace moved to `ATK.PiDigest.DiscreteRepresentationRecovery`. Edits:
* explicit Iff.rfl instead of the rfl tactic

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.DiscreteRepresentationRecovery
abbrev D := ZMod 10
def velocity (a b : D) := b-a
def curvature (a b c : D) := c-2*b+a
theorem recover_next (a b : D) : a+velocity a b=b := by
  unfold velocity
  ring
theorem recover_curvature (a b c : D) : 2*b-a+curvature a b c=c := by
  unfold curvature
  ring
theorem equal_velocity_iff_translation (a b c d : D) :
  velocity a b=velocity c d ↔ b-a=d-c := Iff.rfl
theorem curvature_affine (a b c m t : D) :
  curvature (m*a+t) (m*b+t) (m*c+t)=m*curvature a b c := by
  unfold curvature
  ring
#print axioms recover_next
#print axioms recover_curvature
#print axioms equal_velocity_iff_translation
#print axioms curvature_affine
end ATK.PiDigest.DiscreteRepresentationRecovery
