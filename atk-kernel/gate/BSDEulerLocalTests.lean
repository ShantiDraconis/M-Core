import ATK.BSDEulerPointCount
open PowerSeries ATK.BSDLocalPowerSeries
example : coeff 2 (invOfUnit (goodDenom 2 (-2)) 1) = 2 := by
  rw [coeff_good]; decide
example : coeff 3 (invOfUnit (badDenom (-1)) 1) = -1 := by
  rw [coeff_bad]; decide
example : coeff 1 (invOfUnit (badDenom 0) 1) = 0 := by
  rw [coeff_bad]; decide
