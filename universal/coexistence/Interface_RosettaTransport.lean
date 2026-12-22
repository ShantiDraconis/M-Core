import Coexistence
import RosettaTransport
namespace ShantiCoexistence.InterfaceRosettaTransport
theorem decoder_preserved {A B : Type} (da : A → Nat) (db : B → Nat) (f : A → B) (h : Rosetta.transport da db f) (x : Carrier A) : (db (transport f x).1,(transport f x).2) = (da x.1,x.2) := Prod.ext (h x.1) rfl
end ShantiCoexistence.InterfaceRosettaTransport
