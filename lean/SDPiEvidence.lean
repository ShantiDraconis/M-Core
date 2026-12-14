import Mathlib
namespace SDPiEvidence
def digits : List Nat := [1,4,1,5,9,2,6,5,3,5,8,9,7,9,3,2,3,8,4,6,2,6,4,3,3,8,3,2,7,9,5,0,2,8,8,4,1,9,7,1,6,9,3,9,9,3,7,5,1,0,5,8,2,0,9,7,4,9,4,4,5,9,2,3,0,7,8,1,6,4,0,6,2,8,6,2,0,8,9,9,8,6,2,8,0,3,4,8,2,5,3,4,2,1,1,7,0,6,7,9,8,2,1,4,8,0,8,6,5,1,3,2,8,2,3,0,6,6,4,7,0,9,3,8,4,4,6,0,9,5,5,0,5]
def counts : List Nat := (List.range 10).map fun d => (digits.filter (· == d)).length
theorem sample_length : digits.length = 133 := by decide
theorem sample_counts : counts = [13,10,15,14,14,12,13,9,17,16] := by decide
theorem sample_sum : digits.sum = 619 := by decide
theorem sample_sum_prime : Nat.Prime 619 := by decide
def appendDigit (n d : Nat) := 10*n+d
def offset (n k : Nat) := n+k
end SDPiEvidence
