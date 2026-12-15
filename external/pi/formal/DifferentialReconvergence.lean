import Mathlib
namespace DifferentialReconvergence

def delta (a b : List Int) : List Int := List.zipWith (fun x y => y - x) a b
def mismatches (a b : List Int) : Nat := ((delta a b).filter (· != 0)).length
def matchCount (a b : List Int) : Nat := ((delta a b).filter (· == 0)).length
def baseline (n k : Nat) : ℚ := (Nat.choose n k : ℚ) * 9^(n-k) / 10^n

theorem delta_self (a : List Int) : delta a a = List.replicate a.length 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (x - x) :: delta xs xs = List.replicate (xs.length + 1) 0
    rw [sub_self, ih]
    rfl

theorem witness_delta :
    delta [1,4,9,5,2,2,7,9,2,6,0,0] [1,4,9,6,2,2,8,8,8,8,4,9]
    = [0,0,0,1,0,0,1,-1,6,2,4,9] := by decide

theorem witness_mask :
    mismatches [1,2,3,4,5,6,1,4,9,5,2,2]
      [1,2,3,4,5,6,1,4,9,6,2,2] = 1 := by decide

theorem witness_matches :
    matchCount [1,2,3,4,5,6,1,4,9,5,2,2]
      [1,2,3,4,5,6,1,4,9,6,2,2] = 11 := by decide

theorem witness_gap : (260783215 : Nat) - 259388682 = 1394533 := by decide

#print axioms delta_self
#print axioms witness_delta
#print axioms witness_mask
#print axioms witness_matches
#print axioms witness_gap
end DifferentialReconvergence
