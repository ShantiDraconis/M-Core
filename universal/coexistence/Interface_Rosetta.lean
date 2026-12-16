import Coexistence
import Rosetta
namespace ShantiCoexistence.InterfaceRosetta
def identityTagged (x : Carrier Rosetta.Observation) := (Rosetta.identity x.1,x.2)
theorem identity_injective (x y : Carrier Rosetta.Observation) (h : identityTagged x = identityTagged y) : x = y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  have h' := Prod.mk.inj h
  exact Prod.ext (Rosetta.identity_injective _ _ h'.1) h'.2
end ShantiCoexistence.InterfaceRosetta
