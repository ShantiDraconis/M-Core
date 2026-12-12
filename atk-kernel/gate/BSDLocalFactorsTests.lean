import ATK.BSDLocalFactors
example : (ATK.BSDLocalFactors.goodCoeff 2 (-2) 2).natAbs ≤ (2 : Nat) ^ (2 * 2) :=
  ATK.BSDLocalFactors.goodCoeff_bound (by decide) (by decide) 2
example : (ATK.BSDLocalFactors.badCoeff (-1) 5).natAbs ≤ 1 :=
  ATK.BSDLocalFactors.badCoeff_bound (by decide) 5
