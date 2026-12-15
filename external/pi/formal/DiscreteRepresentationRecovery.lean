import Mathlib
namespace DiscreteRepresentationRecovery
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
  velocity a b=velocity c d ↔ b-a=d-c := by rfl
theorem curvature_affine (a b c m t : D) :
  curvature (m*a+t) (m*b+t) (m*c+t)=m*curvature a b c := by
  unfold curvature
  ring
#print axioms recover_next
#print axioms recover_curvature
#print axioms equal_velocity_iff_translation
#print axioms curvature_affine
end DiscreteRepresentationRecovery
