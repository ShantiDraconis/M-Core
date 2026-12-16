import Coexistence
import Rosetta
namespace ShantiCoexistence.InterfaceRosetta
def identityTagged (x : Carrier Rosetta.Observation) := (Rosetta.identity x.1,x.2)
theorem identity_injective (x y : Carrier Rosetta.Observation) (h : identityTagged x = identityTagged y) : x = y := Prod.ext (Rosetta.identity_injective _ _ (congrArg Prod.fst h)) (congrArg Prod.snd h)
end ShantiCoexistence.InterfaceRosetta
