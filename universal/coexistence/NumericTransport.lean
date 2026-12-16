import ExactTruncation
namespace NumericTransport
open ExactTruncation
def recode (t : Truncation) (b : Nat) : Truncation := truncate (value t) b
theorem recode_preserves_value (t : Truncation) (b : Nat) :
    value (recode t b) = value t := reconstruction (value t) b
theorem recode_canonical (t : Truncation) (b : Nat) (h : 0 < b) :
    canonical (recode t b) := bounded_remainder (value t) b h
theorem recode_composition (t : Truncation) (b c : Nat) :
    recode (recode t b) c = recode t c := by
  unfold recode
  rw [reconstruction]
end NumericTransport
