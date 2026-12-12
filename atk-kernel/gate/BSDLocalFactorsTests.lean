import ATK.BSDLocalFactors
example : (ATK.BSDLocalFactors.goodCoeff 2 (-2) 2).natAbs ≤ (2 : Nat) ^ (2 * 2) :=
  ATK.BSDLocalFactors.goodCoeff_bound (by decide) (by decide) 2
example : (ATK.BSDLocalFactors.badCoeff (-1) 5).natAbs ≤ 1 :=
  ATK.BSDLocalFactors.badCoeff_bound (by decide) 5

open ATK.BSDLocalFactors in
example : (((7 : Int) + 1 - (15 : Int))).natAbs ≤ 7 :=
  trace_bound_from_point_count 7 15 (by decide) (by decide)

open ATK.BSDLocalFactors in
example : (goodCoeff 7 (-7) 4).natAbs ≤ 7 ^ (2 * 4) := by
  simpa using goodCoeff_bound_from_point_count (p := 7) (n := 15)
    (by decide) (by decide) (by decide) 4
