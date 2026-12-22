import Mathlib
namespace PiReturnDifferential
theorem energy_step (s d : Int) : (s+d)^2-s^2=2*s*d+d^2 := by ring
theorem bilateral (l r : Int) : l+0+r=0 ↔ l = -r := by omega
theorem observed_energy_identity : (2 : Int)*(-261908332)+523816664=0 := by decide
#print axioms energy_step
#print axioms bilateral
#print axioms observed_energy_identity
end PiReturnDifferential
