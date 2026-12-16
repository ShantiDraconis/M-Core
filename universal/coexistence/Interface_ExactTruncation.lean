import Coexistence
import ExactTruncation

namespace ShantiCoexistence.InterfaceExactTruncation

open ShantiCoexistence
abbrev TaggedTruncation := Carrier ExactTruncation.Truncation
abbrev TaggedNatural := Carrier Nat

def encode (b : Nat) : TaggedNatural → TaggedTruncation :=
  transport (fun n => ExactTruncation.truncate n b)

def decode : TaggedTruncation → TaggedNatural :=
  transport ExactTruncation.value

theorem reconstruction (b : Nat) (x : TaggedNatural) :
    decode (encode b x) = x := by
  exact Prod.ext (ExactTruncation.reconstruction x.1 b) rfl

theorem canonical (b : Nat) (x : TaggedNatural) (h : 0 < b) :
    ExactTruncation.canonical (encode b x).1 :=
  ExactTruncation.bounded_remainder x.1 b h

theorem encode_state (b : Nat) (x : TaggedNatural) :
    (encode b x).2 = x.2 := rfl

theorem decode_state (x : TaggedTruncation) :
    (decode x).2 = x.2 := rfl

def recode (b : Nat) (x : TaggedTruncation) : TaggedTruncation :=
  encode b (decode x)

theorem recode_preserves_value (b : Nat) (x : TaggedTruncation) :
    decode (recode b x) = decode x :=
  reconstruction b (decode x)

theorem recode_state (b : Nat) (x : TaggedTruncation) :
    (recode b x).2 = x.2 := rfl

-- Addition is implemented by decoding, adding, then encoding.
def addAt (b : Nat) (x y : TaggedTruncation) : TaggedTruncation :=
  encode b (liftBinary Nat.add (decode x) (decode y))

theorem add_preserves_value_and_state (b : Nat) (x y : TaggedTruncation) :
    decode (addAt b x y) = liftBinary Nat.add (decode x) (decode y) :=
  reconstruction b (liftBinary Nat.add (decode x) (decode y))

theorem add_conflict (b : Nat) (x y : ExactTruncation.Truncation) :
    (addAt b (x, .t) (y, .f)).2 = .c := rfl

-- No claim of canonicality at radix zero, or arithmetic on fundamental points.
end ShantiCoexistence.InterfaceExactTruncation
