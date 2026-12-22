import Coexistence
import ExpandedEquality
namespace ShantiCoexistence.InterfaceExpandedEquality
def invertTagged : Carrier ExpandedEquality.Endpoint → Carrier ExpandedEquality.Endpoint := transport ExpandedEquality.invert
theorem invert_twice (x : Carrier ExpandedEquality.Endpoint) : invertTagged (invertTagged x) = x := Prod.ext (ExpandedEquality.inversion_involutive x.1) rfl
theorem state_preserved (x : Carrier ExpandedEquality.Endpoint) : (invertTagged x).2 = x.2 := rfl
end ShantiCoexistence.InterfaceExpandedEquality
