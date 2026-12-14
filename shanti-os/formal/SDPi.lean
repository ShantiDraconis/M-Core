import Mathlib

namespace ShantiDraconis.SDPi

def countDigit (xs : List Nat) (k : Nat) : Nat :=
  (xs.filter (fun d => d == k)).length

def batch0001 : List Nat :=
  [9999, 10137, 9907, 10025, 9968, 10023, 10025, 10025, 9978, 9901]

theorem batch0001_total : batch0001.sum = 99988 := by decide

theorem batch0001_length : batch0001.length = 10 := by decide

theorem batch0001_endpoint : batch0001.sum = 99987 + 1 := by decide

end ShantiDraconis.SDPi
