import Coexistence
import NumericTransport
namespace ShantiCoexistence.InterfaceNumericTransport
abbrev Tagged := Carrier ExactTruncation.Truncation
def recode (b : Nat) : Tagged → Tagged := transport (fun t => NumericTransport.recode t b)
theorem value_preserved (b : Nat) (x : Tagged) : ExactTruncation.value (recode b x).1 = ExactTruncation.value x.1 := NumericTransport.recode_preserves_value x.1 b
theorem state_preserved (b : Nat) (x : Tagged) : (recode b x).2 = x.2 := rfl
end ShantiCoexistence.InterfaceNumericTransport
